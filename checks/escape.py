"""Finite checks for Theorems 23-26. Run with Python 3, assertions enabled."""
from fractions import Fraction as F
from itertools import product


def entry():
    # Local states when all other cells are still pure. The best possible
    # external offer uses a singleton neighbor. Take M large enough for
    # all two-edge offers to beat any one-edge offer. Enumerate all orders,
    # re-visits and all ties, giving each visitor a free choice of time.
    count = 0
    for ell, bridge in product(range(2, 10), (0, 1)):
        d = (ell+1, ell+1+bridge) + (2*ell+1,)*ell
        m = 10*sum(d)**2
        full = frozenset(range(len(d)))
        todo, seen = [frozenset()], set()
        while todo:
            block = todo.pop()
            if block in seen:
                continue
            seen.add(block)
            for i in full:
                rest = block - {i}
                single = full - block - {i}
                actions = [frozenset()] + [frozenset([u]) for u in single]
                if rest:
                    actions.append(rest)

                def score(target):
                    return m*len(target)-d[i]*sum(d[u] for u in target)

                best = max(map(score, actions))
                outside = d[0]+1 if bridge and i == 1 else d[-1]
                if i >= 2 or (bridge and i == 1):
                    assert best > m-d[i]*outside
                if score(rest if i in block else set()) >= best:
                    continue
                for target in actions:
                    if score(target) != best:
                        continue
                    assert not (rest-target) or len(rest-target) == 1
                    new = target | {i}
                    assert new & {0, 1}
                    if i not in block:
                        assert len(new) > len(block)
                    else:
                        assert len(new) == len(block) == 2 and new == {0, 1}
                    todo.append(new)
                    count += 1
    print("cell entry, strictly improving tied transitions:", count)


def landscape():
    ell = 10**30
    eps, nu = F(1, 10**9), F(1, 10**6)
    R = ell*(1+eps)
    d = R+ell+1
    Dmax = d+F(2*(ell+1), ell)+1
    assert R-eps*ell/10-Dmax/2 > F(3, 10)*eps*ell
    assert (d-2*ell)/8 > 2 and Dmax/d < F(1001, 1000)
    for y in (nu, F(1, 2)-nu):
        assert y/2-(1+eps)*y*y > nu/3 > 3*eps
    assert 3*eps+150*eps+200*eps*ell/d+F(1, 10) < F(15, 100)
    assert F(98, 100)*ell-1 > F(47, 100)*d
    assert F(103, 100)*ell-1 > F(51, 100)*d
    assert 1-F(17, 35)-F(1, 100) > F(2, 5)
    prob = F(2, 5)*F(15, 100)/(2+F(4, ell))*F(3, 10)/(F(3, 10)+1+eps)
    assert prob > F(1, 200)
    assert 3*(nu+F(2, ell))+F(1, 10**5) < F(1, 40000)
    print("two-core expansion, gap, eligibility and visit margins: OK")


def cubic():
    alpha = F(1, 30000)
    L = 240000
    K, eta = 10000*L, alpha/10**7
    for g in (10**25, 10**32, 10**45):
        B = 100*g
        b = int((1-eta)*3*(B+1)/(2*K-3*(1-eta)))
        N = B+b+1
        h = F(3*N, 2*K)
        assert B//(b+1) >= 2*L+3
        assert 0 < 3*(h-b+1)/alpha < F(b, 10000)
        assert (h-b)/(3*K*N) >= eta/(2*K*K)
    print("cubic spacing, error budget and normalized gain: OK")


def tune(L):
    # All comparisons are integral or rational, including one-edge tuning.
    # n = ceil(e^L) via a truncated exponential with a geometric tail.
    term = total = F(1)
    for i in range(1, 5*L+1):
        term *= F(L, i)
        total += term
    n = int(total)+1
    assert total+term/4 < n
    k, b, q = n//(L*L), n//L, 10*(n//(10*L**6))
    t = n-k-11*b-24
    d = 20*q
    v = t*d
    e = b*(b-1)+10+19*q*t//10

    def data(j):
        s = k*(k-1)+10+j+t*q
        u = b*(b-1)+10+j
        M = s+u+10*e+v
        return s, u, M, F(j-t*q)+F(s*(v-u), M)
    lo, hi = 0, k*k//5
    assert data(lo)[3] < 0 < data(hi)[3]
    while hi-lo > 1:
        mid = (lo+hi)//2
        if data(mid)[3] > 0:
            hi = mid
        else:
            lo = mid
    s, u, M, phi = data(hi)
    assert data(lo)[3] <= 0 < phi <= 1
    assert 2*max(s+v, u, e)*100 < 19*M
    assert 2*d*(s+u-v) > 3*q*M
    assert phi+q*t-v*F(s+u, M) < 0
    assert q-d*F(s+v, M) > F(q, 2)
    assert 19*q//10-d*F(e, M) < F(q, 5)
    assert 19*q*t//10 < s*F(e, M)
    assert k//5+2+t*q//k <= F(21*k, 100)
    assert 19*q*t//(10*b)+1 < F(21*b, 100)
    print(f"L={L}, n has {len(str(n))} digits, first positive gain and move margins: OK")


if __name__ == "__main__":
    entry()
    landscape()
    cubic()
    for ell in (100, 200, 500):
        tune(ell)
