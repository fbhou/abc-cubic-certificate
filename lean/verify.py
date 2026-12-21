"""Build and audit the Lean 4 formalization with an existing Lean 4.36.0 / Mathlib 4.36.0 installation.

Invokes only the Lean compiler (no network downloads or repository updates).
"""
import argparse
from concurrent.futures import ThreadPoolExecutor, wait, FIRST_COMPLETED
from pathlib import Path
import os
import re
import shutil
import subprocess
import time

HERE = Path(__file__).resolve().parent
STANDARD = {"propext", "Classical.choice", "Quot.sound"}


def default_lean() -> Path:
    exe = "lean.exe" if os.name == "nt" else "lean"
    elan_home = Path(os.environ.get("ELAN_HOME", Path.home() / ".elan"))
    cand = elan_home / "toolchains" / "leanprover--lean4---v4.36.0" / "bin" / exe
    if cand.is_file():
        return cand
    found = shutil.which("lean")
    if found:
        return Path(found)
    return cand


def default_packages() -> Path:
    return HERE / ".lake" / "packages"


def local_graph():
    fs = [*sorted((HERE / "ABC3").glob("*.lean")), HERE / "ABC3.lean", HERE / "Audit.lean"]
    src = {p.relative_to(HERE).with_suffix("").as_posix().replace("/", "."): p for p in fs}
    graph = {}
    for name, path in src.items():
        text = path.read_text(encoding="utf8")
        deps = set(re.findall(r"^import (ABC3(?:\.\w+)*)\s*$", text, re.M))
        if deps - set(src):
            raise ValueError((path, deps - set(src)))
        graph[name] = deps
    return src, graph


def audit(text):
    import audit_names
    if audit_names.generate().strip() != (HERE / "Audit.lean").read_text(encoding="utf8").strip():
        raise RuntimeError("Stale public declaration list. Regenerate with python -B audit_names.py.")
    targets = re.findall(r"^#print axioms (\S+)", (HERE / "Audit.lean").read_text(encoding="utf8"), re.M)
    found = {}
    for m in re.finditer(r"'(\S+)' (?:depends on axioms:\s*\[([^]]*)\]|does not depend on any axioms)", text):
        found[m[1]] = {x.strip() for x in (m[2] or "").split(",") if x.strip()}
    if set(targets) != set(found):
        raise RuntimeError("Missing or extra audit entry " + repr(set(targets) ^ set(found)))
    for decl, ax in found.items():
        if not ax <= STANDARD:
            raise RuntimeError((decl, sorted(ax - STANDARD)))
    print(len(found), "declarations checked for extra axioms.", flush=True)


def main():
    a = argparse.ArgumentParser(description=__doc__)
    a.add_argument("--lean", type=Path, default=default_lean(), help="Path to Lean 4.36.0 compiler executable")
    a.add_argument("--packages", type=Path, default=default_packages(), help="Directory containing built Mathlib 4.36.0 packages")
    a.add_argument("--out", type=Path, default=HERE / ".build", help="Output directory for .olean files")
    a.add_argument("--jobs", type=int, default=1, help="Parallel Lean compiler processes")
    a.add_argument("--memory", type=int, default=4500, help="Lean -M memory limit (MB) per compiler process")
    a.add_argument("--resume", action="store_true", help="Reuse up-to-date .olean files from a previous run")
    a.add_argument("--audit-only", action="store_true", help="Run only Audit.lean against existing .olean files")
    opts = a.parse_args()
    if opts.jobs < 1:
        raise ValueError("jobs must be positive")
    lean = opts.lean.resolve()
    pkg = opts.packages.resolve()
    out = opts.out.resolve()
    if not lean.is_file() or not (pkg / "mathlib/.lake/build/lib/lean/Mathlib.olean").exists():
        raise FileNotFoundError(
            "Point --lean and --packages at an existing matching Lean 4.36.0 and Mathlib 4.36.0 build "
            "(or run `lake exe cache get && lake build` first)."
        )
    dirs = [str(out)] + [str(p / ".lake/build/lib/lean") for p in sorted(pkg.iterdir()) if p.is_dir()]
    (out / "ABC3").mkdir(exist_ok=True, parents=True)
    tmp = out / "tmp"
    tmp.mkdir(exist_ok=True)
    env = {**os.environ, "TEMP": str(tmp), "TMP": str(tmp), "TMPDIR": str(tmp), "LEAN_PATH": os.pathsep.join(dirs)}
    paths, graph = local_graph()

    def one(n):
        started = time.monotonic()
        rel = paths[n].relative_to(HERE)
        target = (out / rel).with_suffix(".olean")
        if opts.resume and n != "Audit" and target.is_file():
            if target.stat().st_mtime_ns >= max(
                [paths[n].stat().st_mtime_ns]
                + [(out / paths[d].relative_to(HERE)).with_suffix(".olean").stat().st_mtime_ns for d in graph[n]]
            ):
                print("Reuse", n, flush=True)
                return
        args = [str(lean), "-j", "1", "-M", str(opts.memory)]
        if n != "Audit":
            args.extend(["-o", str((out / rel).with_suffix(".olean"))])
        p = subprocess.run(
            args + [str(rel)],
            cwd=HERE,
            env=env,
            stdout=subprocess.PIPE,
            stderr=subprocess.STDOUT,
            text=True,
            encoding="utf8",
            errors="replace",
        )
        if p.returncode or "error:" in p.stdout or "declaration uses" in p.stdout:
            print(p.stdout, flush=True)
            raise RuntimeError("Compiler rejected " + n + " exit " + str(p.returncode))
        if n == "Audit":
            audit(p.stdout)
            (HERE / "Audit.log").write_text(p.stdout, encoding="utf8")
        elif p.stdout.strip():
            print(p.stdout, flush=True)
        print("OK", n, round(time.monotonic() - started, 1), "s", flush=True)

    if opts.audit_only:
        return one("Audit")
    pending = set(paths)
    done = set()
    running = {}
    with ThreadPoolExecutor(max_workers=opts.jobs) as pool:
        while pending or running:
            ready = sorted(n for n in pending if graph[n] <= done)
            for n in ready[: opts.jobs - len(running)]:
                running[pool.submit(one, n)] = n
                pending.remove(n)
            if not running:
                raise RuntimeError("cyclic imports")
            finished, _ = wait(running, return_when=FIRST_COMPLETED)
            for fut in finished:
                fut.result()
                done.add(running.pop(fut))
    print("Build and audit passed for", len(done), "files. See the explicit hypotheses in Audit.log.")


if __name__ == "__main__":
    main()
