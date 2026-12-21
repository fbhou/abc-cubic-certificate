"""Regenerate Audit.lean for every public theorem explicitly declared in this project."""
from pathlib import Path
import re

HERE=Path(__file__).resolve().parent
header="""import ABC3
#print ABC3.Twelve.H.SpectralInequality
#print ABC3.Twelve.H.volumeForm
#print ABC3.Twelve.H.measuredAt
#print ABC3.Twelve.H.sample
#print ABC3.Twelve.H.Frame.adjusted
#check ABC3.Twelve.H.SpectralInequality.orders
#print ABC3.Twelve.H.IndependentOrders
#print ABC3.Twelve.H.comparison
#print ABC3.Twelve.H.localTest
#print ABC3.Twelve.H.pays
#print ABC3.Triple.Cubic
#check ABC3.Twelve.bounds
#check ABC3.Twelve.upper
#check ABC3.Sieve.complete
#check ABC3.below36
#check ABC3.cubic_sorted
#check ABC3.abc_cubic
#check ABC3.abc_cubic_real
#print ABC3.CubicClaim
#check ABC3.cubic_claim
"""
def declarations(path):
    names=[]
    stack=[]
    for line in path.read_text(encoding="utf-8").splitlines():
        if line.startswith("namespace "):
            stack.append(line.split()[1])
        if line.startswith("end "):
            if stack.pop()!=line.split()[1]:
                raise ValueError((path,line))
        if m:=re.match(r"^(?:@\[simp\] )?(?:theorem|lemma) ([^\s(]+)",line):
            names.append(".".join([*stack,m[1]]))
    if stack:raise ValueError(path)
    return names

def generate():
    out=header
    names=[]
    for f in [HERE/"ABC3.lean",*sorted((HERE/"ABC3").glob("*.lean"))]:
        targets=declarations(f)
        if not targets:continue
        names+=targets
        out+="\n-- "+str(f.stem)+"\n"
        out+="".join("#print axioms "+name+"\n" for name in targets)
    if len(set(names))!=len(names):raise ValueError("duplicate theorem")
    print(len(names),"explicit public theorem declarations.")
    return out

if __name__=="__main__":
    (HERE/"Audit.lean").write_text(generate(),encoding="utf8")



