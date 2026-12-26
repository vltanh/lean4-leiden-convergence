"""Exact move checks for the two families in the three-hub and dense examples.

Run python3 scripts/checks/modularity.py with assertions enabled. No dependencies.
Each row gives the family, k, count vectors including empty moves,
strict improvements, and maximum normalized gain as an exact fraction.
"""
from fractions import Fraction
from itertools import product
from math import comb

if not __debug__:
    raise RuntimeError("Run without -O to enable assertions")


def check(sparse, k):
    if sparse:
        # Class order a, b, c, private leaves at a, b, c, T, U.
        blocks = [[0, 3, 6], [1, 4, 7], [2, 5]]
        counts = [1, 1, 1, 6*k, k, 15*k, 2*k, 7*k]
        edges = {(0, 3), (1, 4), (2, 5), (0, 6), (2, 6), (0, 7), (1, 7)}

        def adj(i, j):
            return int((min(i, j), max(i, j)) in edges)
    else:
        # Class order E, T, S, P, R.
        blocks = [[1, 2], [3, 4], [0]]
        counts = [8*k, k, 22*k, 21*k, k]

        def adj(i, j):
            return int(abs(i-j) == 1 or (i == j and i != 1))

    nodes = range(len(counts))
    degrees = [sum(adj(i, j)*(counts[j] - (i == j)) for j in nodes) for i in nodes]
    M = sum(x*y for x, y in zip(counts, degrees))
    assert M == (80*k if sparse else 2016*k*k - 52*k)
    # For distinct vertices, w is the pair interaction multiplied by M = 2m.
    w = [[adj(i, j)*M - degrees[i]*degrees[j] for j in nodes] for i in nodes]
    if sparse:
        assert degrees == [15*k, 8*k, 17*k] + [1]*3 + [2]*2
    else:
        assert degrees == [9*k-1, 30*k, 44*k-1, 44*k-1, 22*k-1]
    tests = improvements = best = 0
    for A in blocks:
        for B in blocks + [[]]:
            if A == B:
                continue
            # Aggregate by identical neighborhoods inside each class.
            for xx in product(*(range(counts[i]+1) for i in A)):
                x = dict(zip(A, xx))
                gain = sum(x[i] * (
                    sum(w[i][j]*counts[j] for j in B) -
                    sum(w[i][j]*(counts[j]-x[j]) for j in A)
                ) for i in A)
                tests += 1
                if A == blocks[0] and B == blocks[1]:
                    if sparse and xx[0]:
                        t, y = 2*k - xx[2], 6*k - xx[1]
                        assert gain == k*k - 4*(t-2*k)**2 - 32*y*k - 4*t*y - y*y
                    if not sparse:
                        t, u = xx
                        a, b = 80*k*k+36*k-1, 696*k*k-22*k
                        delta, X = 16*k*k+844*k-22, 12168*k*k-176*k
                        assert gain == (u*(k*delta-a*(22*k-u)) +
                                        t*(2*b*(u-22*k)-X*k-900*k*k*t))
                if gain > 0:
                    improvements += 1
                    assert A == blocks[0] and B == blocks[1]
                    if sparse:
                        assert xx[0] == 1 and xx[2]*2 < k
                    else:
                        t, u = xx
                        assert (22*k-u)*a < k*delta and t*X < 22*k*delta
                    best = max(best, gain)
    if sparse:
        assert Fraction(2*best, M*M) == Fraction(1, 3200)
    else:
        assert best == 22*k*k*(16*k*k+844*k-22)
    print("Sparse" if sparse else "Dense", k, tests, improvements, Fraction(2*best, M*M))
    return tests


if __name__ == "__main__":
    total = sum(check(True, k) for k in [1, 2, 5, 10, 20, 40])
    total += sum(check(False, k) for k in [2, 5, 10, 20, 40])
    print("Total count vectors with destinations", total)
    tail = sum(comb(40, j) for j in range(31, 41))
    assert tail == 373585604
    print("Uniform escape bound for k = 20", Fraction(tail, 2**40))
