"""Shared exact arithmetic for the variable-order spectral certificate.

All logarithms in inequalities are bounded by rational intervals, and all
printed bounds use exact rational directed rounding. Python 3.9+, standard library.
"""
from fractions import Fraction as Q
from itertools import combinations, product
from functools import lru_cache
from math import isqrt

def primes_up_to(n):
    composite = [False] * (n + 1)
    for p in range(2, isqrt(n) + 1):
        if not composite[p]:
            for multiple in range(p * p, n + 1, p):
                composite[multiple] = True
    return [p for p in range(2, n + 1) if not composite[p]]


def check(condition, label):
    if not condition:
        raise ArithmeticError(label)


def fmt_down(x, digits=10):
    """Format rational x rounded down (toward -infinity) to fixed decimal places."""
    x = Q(x)
    scale = 10**digits
    n = (x.numerator * scale) // x.denominator
    sign = "-" if n < 0 else ""
    n = abs(n)
    return f"{sign}{n // scale}.{n % scale:0{digits}d}"


def fmt_up(x, digits=10):
    """Format rational x rounded up (toward +infinity) to fixed decimal places."""
    x = Q(x)
    scale = 10**digits
    n = -((-x.numerator * scale) // x.denominator)
    sign = "-" if n < 0 else ""
    n = abs(n)
    return f"{sign}{n // scale}.{n % scale:0{digits}d}"


def small_log(x):
    """1 <= x <= 2. Lower bound from 20 terms, upper via geometric tail."""
    check(1 <= x <= 2, "range reduction")
    z = (x-1)/(x+1)
    total = 2*sum(z**j/j for j in range(1, 40, 2))
    return total, total + 2*z**41/(41*(1-z*z))


@lru_cache(None)
def logs(x):
    x = Q(x)
    check(x > 0, "logarithm")
    k = x.numerator.bit_length()-x.denominator.bit_length()
    if x < Q(2)**k:
        k -= 1
    lo, hi = small_log(x/Q(2)**k)
    a, b = small_log(Q(2))
    lo += min(k*a, k*b)
    hi += max(k*a, k*b)
    # Round outwards to keep denominators small.
    scale = 10**18
    return Q((lo*scale)//1, scale), Q(-((-hi*scale)//1), scale)


def low(x):
    return logs(x)[0]


def high(x):
    return logs(x)[1]


def F(x, upper):
    return 0 if not x else x*logs(x)[upper]


def gamma_bound():
    def atan(n, terms):
        return sum(Q((-1)**i, (2*i+1)*n**(2*i+1)) for i in range(terms))
    check(16*atan(5, 6)-4*atan(239, 3) > Q("3.14159"), "pi")
    g = sum(Q(1, i) for i in range(1, 101))-high(100)-Q(1, 200)+low(Q("6.28318"))
    check(g > Q("2.41508"), "Euler constant plus log(2 pi)")
    return Q("2.41508")


def line_integral(lines, left, right):
    """Lower integral of the minimum of a*z+b against dz/z^2."""
    points = [left, right]
    for (a, b), (c, d) in combinations(lines, 2):
        if a != c:
            x = Q(d-b, a-c)
            if left < x < right:
                points.append(x)
    points.sort()
    total = Q(0)
    for l, h in zip(points, points[1:]):
        if l == h:
            continue
        a, b = min(lines, key=lambda pair: pair[0]*(l+h) + 2*pair[1])
        total += a * (low(h/l) if a >= 0 else high(h/l)) + b*(1/l-1/h)
    return total


class Profile:
    """An order function that rises from 1 and then falls symmetrically in order."""
    def __init__(self, *cuts):
        bounds = [Q(1)] + [Q(x) for x in cuts]
        n = len(bounds)-1
        check(n % 2 == 1 and bounds == sorted(bounds), "profile endpoints")
        self.segments = [(l, h, min(i, n+1-i))
                         for i, (l, h) in enumerate(zip(bounds, bounds[1:]), 1) if h > l]
        self.M = sum(b*(1/l-1/h) for l, h, b in self.segments)
        self.T = [sum((1/l-1/h)/self.M for l, h, b in self.segments if b == k)
                  for k in range((n+3)//2)]

    def phi(self, reflection=1, included=None):
        """Upper bound C+D+finite contacts divided by 2M, rational flags by default."""
        gamma = gamma_bound()
        intervals = [(1/h, 1/l, b) for l, h, b in reversed(self.segments)]
        C = sum(Q(b*b, 2)*(F(h, 1)-F(l, 0)-F(h-l, 0)-(h-l)*gamma)
                for l, h, b in intervals)
        for (l, h, b), (u, v, d) in combinations(intervals, 2):
            C -= Q(b*d, 2)*(F(v-l, 0)-F(u-l, 1)-F(v-h, 1)+F(u-h, 0))
        D = Q(0)
        contact = Q(0)
        upper = self.segments[-1][1]
        powers = []
        for p in primes_up_to(int(upper)):
            q = p
            while q < upper:
                coefficient = 1 if included is None else included(p, q)
                if coefficient:
                    powers.append((p, q, coefficient))
                q *= p
        for (l, h, b), (u, v, d) in product(intervals, repeat=2):
            D += Q(b*d, 4)*(F(h+v, 1)-F(l+v, 0)-F(h+u, 0)+F(l+u, 1))
            for p, q, coefficient in powers:
                contact += coefficient*b*d*high(p)*max(0, min(h, v/q)-max(l, u/q))
        return (C+reflection*D+contact)/(2*self.M)

    def measured(self, j, h, w, tau=1, ordinary=False, charge=None):
        """S_j is the flag cost. tau gives the derivative loss per order.
        With ordinary=True the local chart is unramified, with integral jets.
        """
        h, w, tau = map(Q, (h, w, tau))
        check(h >= 0 and w >= 0 and tau >= 0, "admissible data")
        if charge is None:
            charge = high(2)/2 + (high(3) if j else -low(3))/4
        value = -w*charge
        for l, r, k in self.segments:
            lines = []
            for i in range(k+1):
                f = h - (k-i)*tau
                if ordinary:
                    f = max(0, f)
                lines.append(((Q(k, 2)-i)*w, i*f))
            value += line_integral(lines, l, r)
        return value/self.M

    def zero(self, d, d2=0):
        d, d2 = Q(d), Q(d2)
        return self.T[2]*min(d, 0) + (self.T[3]*min(0, 2*d, d2)
                                       if len(self.T) >= 4 else 0)


def mean_pair(pf, h0, h1, weights, tau=1, ordinary=False, charge=None):
    return (pf.measured(0, h0, weights[0], tau, ordinary, charge) +
            pf.measured(1, h1, weights[1], tau, ordinary, charge))/2

