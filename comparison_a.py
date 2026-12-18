"""Comparison A. Pair the quadratic/cubic dihedral cover with a cyclic cover of degree 12."""
from bounds import Q, low, high, check, Profile, mean_pair, fmt_down, fmt_up

D = Profile("2.191826", "3.824584", "4.873476")
C = Profile("3.697622", "3.942861", "7.551045", "7.796284", "10.493906")
P = Q(".540894924")
J = 1-P
s, W = Q(".088610059"), Q(".169833042")
B2, B3 = Q(".0615"), Q(".073")
INC = (".381571017", ".289931275", ".174005251")
WEIGHTS = {
    (5, 1): (".278422912", 0, 0),
    (5, 2): (".539622908", 0, ".303757658"),
    (5, 20): ("3.796583747", "2.884779772", "3.468465819"),
    (2, 1): (".835268732", 0, 0),
    (2, 2): ("1.079245816", 0, 0),
    (2, 3): ("1.279828101", ".204832549", 0),
    (2, 4): ("1.477818185", ".409665101", ".322280683"),
    (2, 24): ("4.901368441", "3.536445931", "3.825477297"),
    (2, 45): ("8.934385771", "6.788665029", "7.480876742"),
    (3, 1): (0, 0, 0),
    (3, 2): (0, 0, ".151878827"),
    (3, 3): (0, 0, ".322280683"),
    (3, 12): ("1.755171364", "1.446727881", "1.908770300"),
    (3, 29): ("4.945725648", "4.048669933", "4.870074629"),
}


def corr(pf, first, last, amount):
    last = Q(last)
    check(first < last <= pf.segments[-1][1], "frequency pair")
    return Q(amount)*(Q(1, first)-1/last)/pf.M


def charge(p):
    return W + (B2 if p == 2 else B3 if p == 3 else 0)


def off_c(p, m):
    t = Q(m, 12)
    if p == 2:
        return C.zero(t-2, t-5)
    if p == 3:
        return C.zero(t-Q(3, 2), t-3)
    return C.zero(t-1, t-2)


def off_d(p, m):
    if p == 2:
        if m == 1:
            return Q(1, 6)+D.zero(-1)+corr(D, 2, "4.87", Q(1, 2))
        if m == 2:
            return Q(1, 3)
        return Q(1, 3)+D.zero(Q(-2, 3))+(corr(D, 4, "4.87", 1) if m >= 5 else 0)
    if p == 3:
        return D.zero(min(-Q(1, 2), Q(m, 3)-Q(3, 2)))+corr(D, 3, "4.87", Q(1, 2))
    return D.zero(Q(m, 3)-1)


def saving_a(p, m):
    return charge(p)+P*off_d(p, m)+J*off_c(p, m)


def saving_bc(p, m, weights, later=True):
    short, long, w = map(Q, weights)
    t = Q(m, 2)
    # Bounds used for the stability check.
    check(10*w >= (m-3 if p == 2 else m-1), "weight lower")
    def measured(h, tau, ordinary=False):
        check(5*w <= h and h > 0, "weight upper")
        return C.measured(0, h, w, tau, ordinary, high(2))
    def extra(pf, top, h, wt, amt):
        check(h-Q(top)*wt >= amt, ("first-layer overlap", p, m))
        return corr(pf, p, top, amt)
    if p == 2:
        d = mean_pair(D, t+1, t+1, (short, long), 2)
        if m <= 3:
            d += extra(D, "4.87", t+1, long, 1)/2
            c = C.zero(-1, -3) if m < 3 else 0
        else:
            d += extra(D, "3.25", t+1, long, 1)/2
            if m > 24 or (m == 24 and later):
                d += extra(D, "2.44", t+1, short, 1)/2
            c = measured(m-2, Q(1, 2))
            c += extra(C, "4.6", m-2, w, Q(1, 2))
    elif p == 3:
        if m < 3:
            d = Q(m, 12)+D.zero(Q(m, 3)-Q(3, 2))
            d += corr(D, 3, "4.87", Q(1, 2)-Q(m, 12))
        else:
            d = Q(1, 4)+mean_pair(D, t-Q(3, 2), t-Q(1, 2), (short, long))
        c = C.zero(-Q(1, 2), -1) if m == 1 else measured(m-1, Q(1, 2))
        if m > 12 or (m == 12 and later):
            d += extra(D, "3.1", t-Q(1, 2), long, 1)/2
            c += extra(C, "5.5", m-1, w, Q(1, 2))
        elif m >= 3:
            c += extra(C, "4.6", m-1, w, Q(1, 2))
    else:
        d = mean_pair(D, t, t, (short, long))
        c = measured(m, 1, True)
    return charge(p)-m*s+P*d+J*(c+off_c(p, m))/2


def constants():
    # F=Q(sqrt(3)), finite ramification e=2 at 2,3. Both 5,7 are inert.
    # n=1,2,3,2,1 on the indicated segments. No inert square fits.
    check(C.segments[-1][1] < 11, "prime support")
    for p in [5, 7]:
        check(all(x*x % p != 3 for x in range(p)), "inert")
    local = C.phi(included=lambda p, q: Q(1, 2) if p in (2, 3) else 0)
    ratio = 1+2*C.T[2]+6*C.T[3]
    delta = high(2)+high(3)/2
    phi_c = local+delta*ratio/4
    ph = P*D.phi()+J*phi_c
    base = ph+P*high(3)/4+B2*high(2)+B3*high(3)
    print(f"Phi_D<={fmt_up(D.phi(),10)} Phi_12<={fmt_up(phi_c,10)} base<={fmt_up(base,10)}")
    return base


def certify():
    """Check the incremental argument and the analytic bounds used by comparison A."""
    i0,i1,ic = map(Q, INC)
    delta = P*mean_pair(D, 1, 1, [i0, i1], 0)+J*C.measured(0,1,ic,0,False,high(2))-2*s
    check(delta > 0 and Q(1,10)<=ic<=Q(1,5), "tails")
    check(Q("2.44")*i0 < 1 and Q("3.25")*i1 < 1 and Q("5.5")*ic < 1, "overlap tails")
    check(B3+P*(D.zero(-Q(1,2))+corr(D,3,"4.87",Q(1,2)))+
          J*C.zero(-Q(1,2),-1)>0, "3 outside abc")
    print(f"Comparison A gain slack per two additional orders >= {fmt_down(delta,14)}")
    # F_D <= log(1.87)/2 via its positive cubic root.
    check(Q(".63")**3 > Q(1,4) and Q("1.87")**3 > 3*Q(".63")*Q("1.87")+3 and
          high(Q("1.87"))/2 < Q(".313"), "D arch")
    check(Q(".16")**6>Q(1,2**16) and Q(".708")**6>Q(1,8) and Q(".891")**6 > Q(1,2) and
          high((1+Q(".891"))*2*Q(".891"))/4 < Q(".304"), "C arch")


def raw(p,m):
    ends=sorted(k for (a,k) in WEIGHTS if a==p)
    a=max(k for k in ends if k<=m)
    if a==ends[-1]:
        grow=(*map(Q,INC[:2]),2*Q(INC[2]))
        weights=[Q(z)+(m-a)*g/2 for z,g in zip(WEIGHTS[p,a],grow)]
    else:
        b=min(k for k in ends if k>m)
        weights=[(Q(x)*(b-m)+Q(y)*(m-a))/(b-a)
                 for x,y in zip(WEIGHTS[p,a],WEIGHTS[p,b])]
    return saving_a(p,m),saving_bc(p,m,weights)



