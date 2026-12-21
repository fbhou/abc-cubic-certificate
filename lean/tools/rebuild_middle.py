"""Optional certificate producer for the middle range.

Run this from a checkout with a C++17 compiler and GMP. The default mode
compares regenerated sources as text. It never edits the proof directory.
"""

from argparse import ArgumentParser
from pathlib import Path
import ast
import math
import os
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[1]
CODE = ROOT / 'ABC3'
G = 2048
ANGLES = [0, 4, 5, 6, 7, 8, 9, 10, 12, 15, 19, 24, 32, 40]
EDGES = [0, 1] + [2**k for k in (80,112,128,136,144,148,150,152,154,155)] + [
    (i-8)*2**154 for i in range(12,41)]
MIX = [(0,0,0,0,0), (1,0,0,0,0), (0,1,0,0,0), (0,0,1,0,0),
       (1,1,0,0,0), (1,1,2,0,0), (0,0,0,0,1), (0,0,0,1,0)]


def read_rows():
    src = (CODE/'TwelveRows.lean').read_text('utf8')
    rows = []
    for name in 'BCXSD':
        cols = []
        for j in range(3):
            raw = src.split(f'def data{name}{j} : Column := ⟨')[1].split('⟩')[0]
            cols.append(ast.literal_eval('[' + raw + ']'))
        raw = src.split(f'def data{name} : Source := ⟨')[1].split(', data')[0]
        fees, slope = raw.split('], ')
        all_fees = [int(x) + 295 for x in ast.literal_eval(fees + ']')]
        for c in cols:
            if c[2] != c[3]:
                raise ValueError('The generator needs a single ordinary column')
        table = [[[0]+c[p] for c in cols] for p in (0,1,3)]
        rows.append((int(slope), all_fees, table))
    return rows


def height(p):
    return (p**G).bit_length()-1


def angle(n):
    if n == 0:
        return 0,215*G
    v = height(n)
    return 160*G-v-int(bool(n & (n-1))),160*G-v


def braces(x):
    if isinstance(x, (list,tuple)):
        return '{' + ','.join(map(braces,x)) + '}'
    return str(x)


def search(work, rows, compiler):
    offsets = []
    d = 2**160
    for a,b in zip(EDGES,EDGES[1:]):
        offsets.append((angle(b)[0],angle(a)[1],angle(d-a)[0],angle(d-b)[1]))
    src = 'constexpr int Ls=2048;\n'
    src += 'const Rule data[]=' + braces(rows) + ';\n'
    src += 'const int offs[40][4]=' + braces(offsets) + ';\n'
    (work/'grades.inc').write_text(src,encoding='ascii')
    exe = work/('emit.exe' if os.name=='nt' else 'emit')
    env = dict(os.environ,TMP=str(work),TEMP=str(work),TMPDIR=str(work))
    subprocess.run([compiler,'-O3','-std=c++17','-ftrapv','-I',str(work),
                    str(ROOT/'tools'/'emit.cpp'),'-lgmpxx','-lgmp','-o',str(exe)],
                   cwd=work,env=env,check=True)
    subprocess.run([str(exe)], cwd=work, env=env, check=True)


def mk(*xs):
    return '⟨'+','.join(map(str,xs))+'⟩'


def arr(xs):
    return '['+','.join(map(str,xs))+']'


def tree(items, offset=0):
    if len(items)==1:
        return items[0]
    m=len(items)//2
    return (f'(if i < {offset+m} then '+tree(items[:m],offset)+
            '\n  else '+tree(items[m:],offset+m)+')')


def book(work, rows):
    def val(w, fn):
        return sum(a*fn(r) for a,r in zip(w,rows))

    def packed(w,p,j):
        fields=[2**23+val(w,lambda r:r[2][p][j][m]) for m in range(1,121)]
        if not (min(fields)>=0 and max(fields)<2**24):
            raise OverflowError('24-bit coefficient')
        return hex(sum(x<<(24*k) for k,x in enumerate(fields)))

    def col(w,j):
        return mk(*(packed(w,p,j) for p in (0,1,2)))

    src = """import ABC3.SieveTrace
namespace ABC3.Sieve
set_option maxRecDepth 8192
set_option maxHeartbeats 20000000
"""
    for i,w in enumerate(MIX):
        src+=f'def row{i} : Row := '+mk(val(w,lambda r:r[0]),*(col(w,j) for j in range(3)))+'\n'
    src+='def byId (i : Nat) : Row :=\n  '+tree([f'row{i}' for i in range(len(MIX))])+'\n'
    ps=[p for p in range(2,294) if all(p%k for k in range(2,math.isqrt(p)+1))]
    src+='def keys : List Key := '+arr(mk(p,height(p)) for p in ps)+'\n'
    tickets=(work/'prices.txt').read_text().splitlines()
    for i,v in enumerate(tickets):
        src+=f'def t{i} : Ticket := '+mk(*v.split())+'\n'
    src+='def tickets (i : Nat) : Ticket :=\n  '+tree([f't{i}' for i in range(len(tickets))])+'\n'
    src+=f'def book : Prices := ⟨{len(tickets)},tickets,byId⟩\n'
    for i,(l,h) in enumerate(zip(ANGLES,ANGLES[1:])):
        a,b=EDGES[l],EDGES[h]
        d=2**160
        fees=[str(max(val(w,lambda r:r[1][u]) for u in range(l,h))) for w in MIX]
        item=mk(a,b,angle(b)[0],angle(a)[1],angle(d-a)[0],angle(d-b)[1],'fun i => '+tree(fees))
        src+=f'def zone{i} : Sector := '+item+'\n'
    return src+'end ABC3.Sieve\n'


def literal(v):
    if (len(v)-5)%5:
        raise ValueError('Malformed state')
    spots=arr(mk(mk(p,l),'.'+'abc'[j],u,w) for p,l,j,u,w in zip(*[iter(v[5:])]*5))
    return mk(*v[:5],spots)


def replay(work,f,u,block=384):
    if (f,u)==(1,12):
        block=96
    label=f'{f}_{u}'
    data=[tuple(map(int,line.split())) for line in (work/('sieve'+label+'.txt')).read_text().splitlines()]
    total=len(data)
    steps=(total+block-1)//block
    states={steps:'[]'}
    # Read the prefix traversal backwards to recover the stack at each boundary.
    stk=[]
    for k in range(total-1,-1,-1):
        v=data[k]
        if len(stk)<v[2] or v[0].bit_length()>v[1]:
            raise ValueError('Malformed instruction stream')
        stk=stk[v[2]:]
        stk.insert(0,v[3:])
        if k%block==0:
            states[k//block]=arr(map(literal,stk))
    first,final=[(36,51),(51,215)][f]
    if stk!=[(final,0,0,first*G,final*G)]:
        raise ValueError('Incorrect starting goal')
    prefix='Early' if u<2 else 'Book'
    name='early' if u<2 else 'book'
    head=f"""import ABC3.Sieve{prefix}
namespace ABC3.Sieve
set_option maxRecDepth 32768
set_option maxHeartbeats 100000000
"""

    def stack(n):
        return f'stack{label}_{n}'

    def witness(n):
        return f'w{label}_{n}'

    def join(l,h):
        if l+1==h:
            return witness(h)
        m=(l+h)//2
        return f'(.join {join(l,m)} {join(m,h)})'

    for i in range(steps+1):
        head+=f'private def {stack(i)} : List State := {states[i]}\n'
        if i==0:
            continue
        part=data[block*(i-1):block*i]
        word=0
        for rec in reversed(part):
            word=(word<<rec[1])+rec[0]
        head+=f"""private theorem {witness(i)} : Trace keys {name} zone{u} {stack(i-1)} {stack(i)} :=
  .replay {len(part)} {hex(word)} (by decide +kernel)
"""
    head+=f"""theorem done{label} : Trace keys {name} zone{u} [root {first} {final}] [] :=
  {join(0,steps)}
end ABC3.Sieve
"""
    return head


def main():
    parser=ArgumentParser(description=__doc__)
    parser.add_argument('--cxx', default='g++')
    parser.add_argument('--out', type=Path, help='write regenerated proposals in an empty directory')
    args=parser.parse_args()
    base=ROOT/'.build'
    base.mkdir(exist_ok=True)
    rows=read_rows()
    with tempfile.TemporaryDirectory(dir=base) as tmp:
        work=Path(tmp)
        search(work, rows, args.cxx)
        texts={'SieveBook':book(work,rows)}
        for f in (0,1):
            for u in range(len(ANGLES)-1):
                texts[f'SieveCase{f}_{u}']=replay(work,f,u)
        if args.out:
            args.out.mkdir(parents=True,exist_ok=True)
            if any(args.out.iterdir()):
                raise ValueError('Choose an empty output directory')
            for label,s in texts.items():
                (args.out/(label+'.lean')).write_text(s,encoding='utf8')
        else:
            for label,s in texts.items():
                if (CODE/(label+'.lean')).read_text('utf8').strip()!=s.strip():
                    raise ValueError('Different proposed certificate: '+label)
            print(len(texts),'regenerated files match the supplied Lean sources.')


if __name__=='__main__':
    main()

