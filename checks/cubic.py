"""Exact cubic-entry tests. Standard library only, with assertions enabled.

This reduced graph tests the matching and mixed-unit entry mechanism.
It is not used to infer the expansion of the asymptotic family.
"""
from collections import Counter, deque
from fractions import Fraction as F
from random import Random

K, M, D = 6, 32, 8
N = M*D
n = 2*K*N


def vertex(c, i, side, j):
    return ((c*M + i % M)*2 + side)*D+j


def make_graph():
    g = [set() for _ in range(n)]

    def join(a, b):
        assert a != b and b not in g[a]
        g[a].add(b)
        g[b].add(a)

    for c in range(K):
        for i in range(M):
            for side, cycle, chords in ((0, 1, (2, 4, 5)), (1, 3, (6, 7, 8))):
                def v(j, offset=0):
                    return vertex(c, i+offset, side, j)
                for j in range(D-1):
                    join(v(j), v(j+1))
                join(v(D-1), v(0, cycle))
                for j, offset in enumerate(chords):
                    join(v(2+2*j), v(3+2*j, offset))
            join(vertex(c, i, 0, 0), vertex(c, i, 1, 0))
            dest = c if i else (c+1) % K
            join(vertex(c, i, 0, 1), vertex(dest, i+9, 1, 1))

    assert all(len(x) == 3 for x in g)
    seen, todo = {0}, [0]
    while todo:
        for z in g[todo.pop()] - seen:
            seen.add(z)
            todo.append(z)
    assert len(seen) == n
    for c in range(K):
        left = {vertex(c, i, 0, j) for i in range(M) for j in range(D)}
        right = {vertex(c, i, 1, j) for i in range(M) for j in range(D)}
        b = sum(len(g[x] & right) for x in left)
        assert F(3*N*N, n)-b == 1
    return g


def quotient(g, a):
    links = [Counter() for _ in range(n//a)]
    for x in range(n):
        for y in g[x]:
            if x//a != y//a:
                links[x//a][y//a] += 1
    assert all(max(line.values()) == 1 for line in links)
    if a < 2*D:
        for x, row in enumerate(links):
            assert row[x ^ 1] == 1
            assert len({y//2 for y in row}) == len(row)
    return links


def phase(links, a, order):
    # Maintain actual community membership. All scores multiplied by n.
    groups = [{x} for x in range(len(links))]
    owner = list(range(len(links)))
    queue, pending = deque(order), set(order)
    while queue:
        x = queue.popleft()
        pending.remove(x)
        current = owner[x]
        offers = Counter()
        for v, count in links[x].items():
            offers[owner[v]] += count
        stay = n*offers[current]-3*a*a*(len(groups[current])-1)
        candidates = []
        for t, edges in offers.items():
            if t != current:
                candidates.append((n*edges-3*a*a*len(groups[t]),
                                   -(x*a ^ (min(groups[t])*a)), t))
        if not candidates or max(candidates)[0] <= max(0, stay):
            assert stay >= 0
            continue
        _, _, target = max(candidates)
        groups[current].remove(x)
        groups[target].add(x)
        owner[x] = target
        for y in links[x]:
            if owner[y] != target and y not in pending:
                queue.append(y)
                pending.add(y)
    return {frozenset(x) for x in groups if x}


def harness():
    g = make_graph()
    rng = Random(20261223)
    print(f"Connected simple cubic graph: {n} vertices, {3*n//2} edges")
    print("Normalized gain of a side split:", F(1, 3*n//2))
    for a in (1, 2, 4, 8):
        links = quotient(g, a)
        assert n > 3*a*a
        expected = {frozenset((x, x+1)) for x in range(0, n//a, 2)}
        order = list(range(n//a))
        for run in range(24):
            if run > 0:
                rng.shuffle(order)
            assert phase(links, a, order) == expected
        print(f"Size {a}: {len(expected)} sibling pairs, 24 queues matched")
        # Next phase is conditional on successful sibling contractions.
    links = quotient(g, 2*D)
    expected = {frozenset(range(c*M, (c+1)*M)) for c in range(K)}
    for run in range(24):
        # Interleave the orders within the cores without reordering them.
        cores = [c for c in range(K) for _ in range(M)]
        rng.shuffle(cores)
        used = Counter()
        order = []
        for c in cores:
            order.append(c*M+used[c])
            used[c] += 1
        assert phase(links, 2*D, order) == expected
    print(f"Mixed units: {K} intact cores, 24 interleavings matched")


def constants():
    H, K0 = 2**110, 2**32
    eta, alpha = F(1, 2**44), F(1, 30000)
    q = (1-eta)*3*H/(2*K0)
    assert q.denominator == 1 and q % 2 == 0
    assert H//(128*q)*128 >= 2*240000+3
    assert H//4 + 4*(H//64) + q < H
    assert 6*H/K0 < H//64-1
    assert F(267, 100)**64 > 10**27
    assert F(2, 10**27)+F(2, H) < F(1, 10**26)
    assert F(64, 2**11)*F(11, 4)**3 < 1
    for order in (10**35, 10**60, 10**100):
        h = F(3*order, 2*K0)
        b = (1-eta)*h-1
        assert 3*(h-b+1)/alpha < b/10000
        assert b/(2*K0*order) > F(4, 10**20)
    print("Port budgets, spacing, expansion estimate and exponent margins matched")


if __name__ == "__main__":
    constants()
    harness()
