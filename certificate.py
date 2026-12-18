"""Exact certificate for cyclic C12 with four Pade auxiliary marks.
All arithmetic decisions use integers and rational bounds. Python 3.9+.
"""
from fractions import Fraction as Q
from itertools import combinations, product
from math import comb, gcd, floor
from bounds import Profile, line_integral, gamma_bound, high, low, F, check
from bounds import primes_up_to, fmt_down, fmt_up

from pathlib import Path
import argparse
import comparison_a as first
from comparison_a import raw as earlier

# Parameters used in the three analytic comparisons. The primary bands
# always have orders 1,2,3,2,1. The remaining marks have order 1.
ALL_ROWS = [[1], [13,11], [325,1150,253], [2405,19425,17871,1771],
            [16835,243460,511266,211876,11891]]
ALL_FROB = [[],[11,13],[11,13,23,25],[11,13,23,25,37],[11,13,23,25,37,47,49]]
K = Q(3)
bits = 1200
sharp_bits = 1064
L, La = Q(".00134"),Q(".00177")
phase_caps = [
    (545000,589000,794000,889000),
    (967000,1057000,1346000,1457000),
    (935000,1024000,1308000,1416000)]
drifts = [7800,1066,0]
steps = list(range(1,25)) + [27,30,36,40,45,50,60,80,100,120,150,200,250,300]


def configure(i):
    global main,polys,frob,bands,M,weights,cost,s,W,B2,B3,profile
    profile=i
    x,y,z,t,l,ss,ww,b,c=[
        ("4.20","4.50","7.50","7.80",3,".1001593",".16368",".28",".098"),
        ("4.68","5","7","7.32",3,".09478820",".116814",".271",".093"),
        ("4.72","5.06","6.94","7.28",4,".10067176",".111647",".284",".099")
    ][i-1]
    main=Profile(x,y,z,t,11)
    polys=ALL_ROWS[:l+1]
    frob=ALL_FROB[:l+1]
    bands=[(a,bnd,k,0) for a,bnd,k in main.segments]+[
        (Q(12*j+1),Q(12*j+11),1,j) for j in range(1,l+1)]
    M=sum(k*(1/a-1/bnd) for a,bnd,k,j in bands)
    weights=[sum(k*(1/a-1/bnd)/M for a,bnd,k,j in bands if j==i0) for i0 in range(l+1)]
    cost=sum((12*j+1)*weights[j]/12 for j in range(l+1))
    s,W,B2,B3=map(Q,(ss,ww,b,c))


def coprime(a,b):
    a,b=list(map(Q,a)),list(map(Q,b))
    while b:
        while len(a)>=len(b):
            f=a[-1]/b[-1]
            for i in range(1,len(b)+1):
                a[-i]-=f*b[-i]
            while a and a[-1]==0:a.pop()
        a,b=b,a
    return len(a)==1


def maps():
    for i, row in enumerate(polys):
        check(len(set(frob[i]))==len(frob[i]), "no duplicate shift")
        check(coprime(row, row[::-1]), "common zero")
        coeffs = [sum(v*(comb(12*j+1,k)-comb(12*(i-j),k)) for j,v in enumerate(row))
                  for k in range(2*i+2)]
        check(coeffs[:-1]==[0]*(2*i+1) and coeffs[-1]!=0, "contact order")
        if i:
            check(gcd(row[0]*row[-1],6)==1 and sum(row)%6==0, "bad prime endpoints")
        for q in frob[i]:
            p = {25:5,49:7}.get(q,q)
            check(p in primes_up_to(q) and q in (p,p*p) and q%12 in (1,11) and q>2*i+1,
                  "prime power")
            e=q if q%12==1 else -q
            # X P_i(X^12) = X^e Q_i(X^12) in the Laurent polynomial ring mod p.
            lhs=[(12*j+1,a%p) for j,a in enumerate(row) if a%p]
            rhs=[(12*j+e,a%p) for j,a in enumerate(row[::-1]) if a%p]
            check(lhs==rhs and coeffs[-1]%p==0, ("Frobenius",i,q))


def overlap(l,h,x,y,q):
    return max(Q(0),1/max(l,q*x)-1/min(h,q*y))


def spectral():
    gam=gamma_bound()
    iv=[(1/h,1/l,k,i) for l,h,k,i in reversed(bands)]
    same=sum(Q(k*k,2)*(F(h,1)-F(l,0)-F(h-l,0)-(h-l)*gam) for l,h,k,_ in iv)
    for (l,h,k,i),(u,v,j,t) in combinations(iv,2):
        b=int(i!=t)
        sign=2*b-1
        same+=sign*Q(k*j,2)*(F(v-l,b)-F(u-l,1-b)-F(v-h,1-b)+F(u-h,b))
    opposite=sum(Q(k*j,4)*(F(h+v,1)-F(l+v,0)-F(h+u,0)+F(l+u,1))
                 for (l,h,k,i),(u,v,j,t) in product(iv,repeat=2))
    scalar=Q(0)
    for p in primes_up_to(59):
        step=p if p<=3 or p%12 in (1,11) else p*p
        q=step
        while q<bands[-1][1]:
            scalar+=high(p)/(2 if p<=3 else 1)*sum(
                k*j*overlap(l,h,u,v,q) for (l,h,k,i),(u,v,j,t) in product(bands,repeat=2))
            q*=step
    different=(high(2)+high(3)/2)*sum(k*k*(1/l-1/h) for l,h,k,_ in bands)/(4*M)
    phi=(same+opposite+scalar)/(2*M)+different
    bonus=Q(0)
    for l,h,k,i in bands:
        for q in frob[i]:
            p={25:5,49:7}.get(q,q)
            check(1+h/6<=q, "weighted overlap")
            bonus+=low(p)*overlap(l,h,Q(1),Q(11),q)/M
    print(f"phi <= {fmt_up(phi,10)}, Frobenius >= {fmt_down(bonus,10)}")
    return phi-bonus


def pair(p, top, amount, shift=1, all_slots=False):
    # Only pairs starting at a primary slot. Top is the high frequency endpoint.
    return sum(Q(amount)*overlap(l,min(h,Q(top)),Q(1),Q(11),p**shift)/M
               for l,h,k,i in bands if (not i or all_slots) and l<top)


def active(h,tau=1,ordinary=False):
    # Main contact h, w=h/6. Tail contact at least (2i+1)h.
    h=Q(h)
    w=h/6
    value=main.measured(0,h,w,tau,ordinary,high(2))*main.M
    for l,r,k,i in bands:
        if i:
            value+=line_integral([(w/2,0),(-w/2,(2*i+1)*h)],l,r)
    return value/M


def zero(d,e):
    return main.zero(d,e)*main.M/M


def inactive(p,m):
    h=Q(m,12)
    if p==2:
        return zero(h-2,h-5)+pair(2,bands[-1][1],min(h,Q(1,2)),2,True)
    if p==3:
        return zero(h-Q(3,2),h-3)+pair(3,bands[-1][1],min(h,Q(1,2)),2,True)
    return zero(h-1,h-2)


def measured(p,m):
    if p>=5:
        return active(m,1,True)
    if profile==1 and p==2 and m==2:
        return sum(weights[1:])+zero(0,-1)
    if p==2 and m<=(2 if profile==1 else 3):
        return sum(weights[1:])+(zero(-1,-3) if m<3 else 0)
    if p==3 and m==1:
        return sum(weights[1:])+zero(-Q(1,2),-1)
    h=m-(2 if p==2 else 1)
    return active(h,Q(1,2))+pair(p,6-Q(3,h),Q(1,2))


def savings(p,m):
    un=inactive(p,m)
    base=W+(B2 if p==2 else B3 if p==3 else 0)
    return base+un,base+(measured(p,m)+un)/2-s*m


def local():
    rise=active(1,0)-2*s
    check(rise>0,"increment")
    check(zero(-Q(1,2),-1)+B3>0,"3 outside abc")
    for p,lim in [(2,182),(3,116),(5,80)]:
        margins=[[],[]]
        for m in range(1,lim+1):
            for i,a in enumerate(savings(p,m)):
                target=(La if not i else L)*min(m-1,(100 if not i else 120)/low(p))
                margins[i].append((a-target,m))
        for i,v in enumerate(margins):
            margin,m=min(v)
            print(p,'a' if not i else 'bc',f">= {fmt_down(margin,10)} min at {m}")
            check(margin>0, ("local",p,i,m))
        check((lim-1)*low(p)>120 and lim>60,"saturation")
    print("slope slack >=",fmt_down(rise,14))


def sixth(t):
    n=10**9
    a,b=0,n
    z=t*n**6
    while b-a>1:
        c=(a+b)//2
        if c**6>=z:b=c
        else:a=c
    return Q(b,n)


def arch(l,h):
    # Upper bound for u in [l,h]. Incl. s log(c/b).
    x,y=sixth(h),sixth(1-l)
    val=weights[0]*high((1+x)*(x+y))/4-s*low(1-h)
    for i, row in enumerate(polys[1:],1):
        def plus(coef):
            return sum(v*h**j for j,v in enumerate(coef))
        def minus(coef):
            pos,neg=Q(0),Q(0)
            for j,v in enumerate(coef):
                a=v*l**j*(1-h)**(i-j)
                b=v*h**j*(1-l)**(i-j)
                pos,neg=(pos-a,neg-b) if j%2 else (pos+b,neg+a)
            return max(abs(pos),abs(neg))
        v=(x*plus(row)**2+plus(row[::-1])**2)*(x*minus(row)**2+y*minus(row[::-1])**2)
        val+=weights[i]*high(v)/4
    return val


def finish():
    base=spectral()+B2*high(2)+B3*high(3)
    H=bits*low(2)
    check((1-1/K)*H-high(2)>120 and (1-1/K)*H-32*high(2)>100,"excess")
    # Twice a flag mass plus ALL mark masses is bounded by the total flag mass.
    check((1-1/K)/10>Q(2,60),"stability slope")
    check(((1-1/K)*H-3*high(2))/10>Q(2,5)*(H/12+high(2))+M/2,"stability")
    eps=2*s-cost-W/K
    check(eps>0,"positive slack")
    print("slope exponent <=",fmt_up(W/(2*s-cost),10),
          "eps >=",fmt_down(eps,12),
          "base <=",fmt_up(base,10))
    small=base+arch(Q(0),Q(1,2**32))
    big=base+max(arch(Q(i,128),Q(i+1,128)) for i in range(64))
    for x,y in [(small,2*120*L+eps*H),(big,2*120*L+100*La+eps*H)]:
        print("constant <=",fmt_up(x,10),"limit >=",fmt_down(y,10))
        check(x<y, "large-height contradiction")
    # Sharper analytic threshold (Corollary 6.3).
    Hs=sharp_bits*low(2)
    check((1-1/K)*Hs-high(2)>120 and (1-1/K)*Hs-32*high(2)>100,"sharp excess")
    check(((1-1/K)*Hs-3*high(2))/10>Q(2,5)*(Hs/12+high(2))+M/2,"sharp stability")
    for x,y in [(small,2*120*L+eps*Hs),(big,2*120*L+100*La+eps*Hs)]:
        print(f"bits={sharp_bits} constant <= {fmt_up(x,10)} limit >= {fmt_down(y,10)}")
        check(x<y, "sharp large-height contradiction")



def first_bounds():
    first.certify()
    check(2642245**3 < 2**64 < 2642246**3, "small-range cap")
    base=first.constants()
    slope=2*first.s-first.P/6-first.J/12
    check(first.W/3-slope < Q(drifts[0],10**6),"first drift")
    first_bounds=[]
    for r,y in [(32,Q(".025")),(16,Q(".16"))]:
        check(y**6>=Q(1,2**r),"u")
        first_bounds.append(base+first.P*(high(2)/3+Q(1,2**(1+2*r//3)))
                            +first.J*y/2+2*first.s/2**r)
    first_bounds.append(base+first.P*Q(".313")+first.J*high(Q("1.708"))/2+
                        first.s*high(Q(8,7)))
    first_bounds.append(base+first.P*Q(".313")+first.J*Q(".304")+first.s*high(2))
    check(all(a*10**6<b*low(2) for a,b in zip(first_bounds,phase_caps[0])),"first intercept")
    # Stability of the cyclic part of comparison A: all mark mass M/2 may sit on one line.
    check((64*(1-1/K)-3)*low(2)/10 > Q(2,5)*(64*high(2)/12+high(2))+first.C.M/2,"first stability")
    check((1-1/K)/10>Q(2,60),"first stability slope")
    for i in [1,2]:
        configure(i)
        maps()
        check(active(1,0)>2*s and W/3-(2*s-cost)<Q(drifts[i],10**6),"drift")
        check(B3+zero(-Q(1,2),-1)>0,"3 outside abc")
        check((64*(1-1/K)-3)*low(2)/10>Q(2,5)*(64*high(2)/12+high(2))+M/2,
              "stability")
        base=spectral()+B2*high(2)+B3*high(3)
        out=[]
        for stop,count in [(Q(1,2**32),1),(Q(1,2**16),1),(Q(1,8),64),(Q(1,2),64)]:
            out.append((base+max(arch(stop*j/count,stop*(j+1)/count)
                                 for j in range(count)))/low(2))
        print("Profile",i,"intercepts <=",*[fmt_up(v,8) for v in out])
        check(all(a*10**6<b for a,b in zip(out,phase_caps[i])),("intercepts",i))


def local_rows():
    data=[]
    for i in range(3):
        if i:
            configure(i)
        rows=[]
        for m in steps:
            row=[]
            for p in [2,3,5]:
                a,b=earlier(p,m) if not i else savings(p,m)
                if not i and p==5 and m==6:
                    b=max(b,first.saving_bc(5,m,["1.2764883",".7101837",".9771308"]))
                for v in [a,b]:
                    check(v>=0,("negative raw bound",i,m,p))
                row.extend([floor(v*10**6) for v in [a,b]])
            check(min(row)>=0 and (m<=3 or min(x-y for x,y in zip(row,rows[-1]))>=0),
                  ("monotone table",m,i))
            rows.append(row)
        data.append(rows)
    # Verify all gaps between anchors as well as the tail starting at 300.
    # Beyond 300 all unmeasured gains have saturated and all measured
    # increments are bounded from below as in the corresponding notes.
    for i in range(3):
        if i:
            configure(i)
        j=0
        for m in range(1,301):
            if m in steps:
                j=steps.index(m)
                continue
            for k,p in enumerate([2,3,5]):
                a,b=earlier(p,m) if not i else savings(p,m)
                row=data[i][j]
                check(a*10**6>=row[2*k] and b*10**6>=row[2*k+1],("gap",i,m,p))
    return data


def header(data):
    out=["// Generated rational lower bounds. Unit = 1/1000000.",
        "constexpr B drift[3]={"+",".join(map(str,drifts))+"};",
        "constexpr B fee[3][4]={"+",".join("{"+",".join(map(str,f))+"}" for f in phase_caps)+"};",
        "const Entry source[]={"]
    for j,m in enumerate(steps):
        out.append("{"+str(m)+",{"+",".join("{"+",".join(map(str,c[j]))+"}" for c in data)+"}},")
    return "\n".join(out+["};",""])


if __name__=="__main__":
    ap=argparse.ArgumentParser()
    ap.add_argument("--generate",action="store_true",help="write the table after verifying its derivation")
    args=ap.parse_args()
    first_bounds()
    data=local_rows()
    h=header(data)
    path=Path(__file__).with_name("bounds.inc")
    if args.generate:
        path.write_text(h,encoding="ascii")
    check(path.read_text(encoding="ascii")==h,"table differs from computed bounds")
    configure(3)
    maps()
    local()
    finish()
    print("Cubic analytical certificate and finite table passed.")

