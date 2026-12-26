"""Recompute volume and error bounds without allocating the large graphs.

All parameters and score comparisons are integers or exact fractions.
The degree-budget examples test the tuning step, not random queues.
Run Python 3.10 or newer with assertions enabled.
"""
from fractions import Fraction as F
from math import isqrt

if not __debug__:
    raise RuntimeError("Enable assertions")


def fixed():
    L, d = 120, 500
    k = 20000
    j = 2250
    rho = 21*k-1+j
    sigma = rho+4*L
    mu = sigma*F(rho-d*L, j-F(401*L,100))
    mean = (mu-sigma-rho-d*L)/((d-4)*L)
    u = isqrt(int(mean))
    while u*(u-1)+1 < mean:
        u += 1
    assert u == 39 and 1439 < mean < 1440
    assert (u-1)*(u-2)+1 <= mean <= u*(u-1)+1
    gap = j-4*L-sigma*(rho-d*L)/mu
    assert gap == F(L,100)
    for x in [d*(sigma+d*L)/mu, d*rho/mu]:
        assert F(24, 10) < x < F(28, 10)
    assert d*(sigma+rho-d*L)/mu > F(45, 10)
    assert 22*k+j+4*L <= 450000
    assert k-F(450000*3, d) > j+1
    assert j+4*L+F(450000*6, d) <= 8200
    assert F(k, 2)-2-8200 >= 1700
    assert F(11, 5)**10 / 3**9 < F(7, 10)**5
    assert F(11, 5)**4 / 3**3 < F(7, 8)
    assert 9*3**2 < 128
    print("Fixed cap", 450000, "padding sizes", u-1, u, "limit gap/t", gap/L)


def budget(g, k, base_edges, remainder):
    d0 = 10**9
    d = d0*k
    f = 10*(d0-1)
    n = 10*d0*g*k + remainder
    assert n//(10*d0*k) == g and k % 10**11 == 0
    t = g*k//10**11
    H = 1+F(2*base_edges, 64*g)
    u = isqrt(int(k*k*4*d0*H/(3*f)))
    assert k//4 < u < k//2
    spare = n-2*g*k-4-t-g*f*u
    assert spare > 0
    # One seed pair in each copy, five edges per copy.
    b0 = g*k*(k-1)+2*base_edges*(k//8)**2+10
    s0 = b0+k*t
    v = d*t
    M0 = s0+b0+v+g*f*u*(u-1)+(d-k)*t+2*spare

    def gap(j):
        return j-k*t-F((s0+j)*(b0+j-v), M0+2*j)

    target = F(g*k, 10**8)
    lo, hi = 0, g*k*(3*k//d0)
    assert gap(lo) < 0 and gap(hi) > target
    while hi > lo+1:
        j = (lo+hi)//2
        if gap(j) >= target:
            hi = j
        else:
            lo = j
    s, b, M = s0+hi, b0+hi, M0+2*hi
    assert gap(lo) < target <= gap(hi) <= 2*target
    assert 0 < gap(hi)-gap(lo) <= 1
    assert M <= 3*d0*g*k*k
    assert abs(F(M, g*k*k) - F(4*d0, 3)*H) <= 10+F(60*d0, k)
    for w in [s+v, b]:
        assert F(7, 10) < F(d0*w, M) < F(8, 10)
    assert F(d*(s+b-v), M) > F(14*k, 10)
    assert F((u-1)*(k-1), 6*d0*k) > k//10**11
    assert 7*k <= d and F(k, 8)-F(21*k, d0) > F(4*k, d0)+1
    assert F(k, 25000)-F(k, 10**6)-2 >= F(k, 30000)
    print("Budget", g, k, base_edges, "J", hi, "ceiling", d, "bracket verified")


def residues():
    total = 0
    for M in range(1, 201):
        for d in range(1, M+1):
            counts = [0]*M
            for a in range(M):
                counts[d*a % M] += 1
            running = 0
            for q in range(1, M):
                running += counts[q]
                assert running <= q
                total += 1
    print("Positive residue thresholds checked", total)


if __name__ == "__main__":
    fixed()
    for size in [101, 65535, 10**8]:
        for width in [10**11, 10**13, 10**100]:
            for E, extra in [(size-1, 0), (10*size, 10**10*width-1)]:
                budget(size, width, E, extra)
    residues()
