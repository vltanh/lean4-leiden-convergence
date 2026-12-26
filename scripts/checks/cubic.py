"""Exact cubic-entry tests. Standard library only, with assertions enabled.

This reduced graph tests the matching and mixed-unit entry mechanism.
It is not used to infer the expansion of the asymptotic family.
"""
from collections import Counter, deque
from fractions import Fraction as F
from itertools import combinations, permutations, product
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


def switching():
    """Exhaust the involution with a nonempty forbidden graph.

    This tiny system tests the injection even below the size needed
    for the nine-tenths bound in the existence proof.
    """
    nodes = tuple(range(6))
    legal = {p for p in permutations(nodes)
             if all(p[i] != i and p[p[i]] != i and {i, p[i]} != {0, 1}
                    for i in nodes)}
    assert len(legal) == 96

    def swap(p, x, y):
        q = list(p)
        q[x], q[y] = q[y], q[x]
        return tuple(q)

    choices = {(p, x): [y for y in nodes if swap(p, x, y) in legal]
               for p in legal for x in nodes}
    count = 0
    for k in range(1, 4):
        for target in combinations(nodes, k):
            for x in target:
                rest = sorted(set(target) - {x})
                for j in range(k):
                    for fixed in combinations(rest, j):
                        outputs = set()
                        for p in legal:
                            if p[x] not in target or any(p[i] not in target for i in fixed):
                                continue
                            for y in choices[p, x]:
                                q = p if y in fixed else swap(p, x, y)
                                assert q in legal and q[y] in target
                                assert all(q[i] in target for i in fixed)
                                assert (q, y) not in outputs
                                outputs.add((q, y))
                                count += 1
    assert count == 9216
    print(f"Switching injection: {count:,} legal input pairs matched")


def shuffled_balls():
    """Check the joint earliest-slot law on two padded balls of size three."""
    counts = Counter()
    for order in permutations(range(7)):
        a = next(x for x in order if x < 3)
        b = next(x-3 for x in order if 3 <= x < 6)
        for u, v in product(range(4), repeat=2):
            counts[a, u, b, v] += 1
    assert len(counts) == 144 and set(counts.values()) == {560}
    print("Shuffle: 144 joint events, 560 preimages each")


def constants():
    H, K0 = 2**110, 2**20
    eta, alpha = F(1, 2**44), F(1, 30000)
    q = (1-eta)*3*H/(2*K0)
    assert q.denominator == 1 and q % 2 == 0
    assert H//(128*q)*128 >= 2*240000+3
    assert H//3 + H//2 + 4*(H//64) + q <= H
    assert 27*F(4, 5)**29 <= F(1, 16)
    assert q == 3*(2**89-2**45)
    for depth in (16, 93, 94, 100, 150):
        cells = 2**depth-1
        units = (H//64)*cells
        assert 70*H <= units
        assert (H//3)*units//2 >= 40*H*H
        for banned, r, slots in ((H//2, q-1, units*(q-1)),
                                 (2*H, H//4, units*(H//4)),
                                 (3*H, H//2, (H//3)*units//2)):
            assert 20*(banned+2*r)*r <= slots
        order = 2*H*K0*units
        assert F(3*H*H, order) <= F(1, 128)
        bits = K0*(H//64)*sum(2**(depth-1-j)*(j+1) for j in range(depth))
        assert bits*10**29 <= order
        assert sum(order//2**(j+1) for j in range(111)) <= order
        if depth >= 94:
            assert F(6*H, K0*cells) <= F(1, 2)
        assert q*units-1 == (1-eta)*F(3*H*units, 2*K0)-1
    assert 6*H/K0 < H//64-1
    assert 2*20*(1-F(1, 128)) >= 39
    assert F(2718, 1000)**39 > 8*10**16
    assert 1/(1+F(15, 10**18)) <= 1-F(1, 8*10**16)
    assert F(15, 10**18)+F(1, 10**29) < F(2, 10**17)
    assert F(153, 10**18)-F(2, 10**17) > F(13, 10**17)
    assert (1-F(1, 4))*F(1, 40*50) - F(3, 2*10000) == F(9, 40000)
    for order in (10**35, 10**60, 10**100):
        h = F(3*order, 2*K0)
        b = (1-eta)*h-1
        assert 3*(h-b+1)/alpha < b/10000
        n0 = 2*K0*order
        assert b/n0 >= F(681, 10**15)
        assert K0 <= 1+F(n0, 10**27)
        assert 9*b/40000-F(n0, 10**27) >= F(153*n0, 10**18)
    print("Port budgets, spacing, expansion estimate and exponent margins matched")


if __name__ == "__main__":
    constants()
    switching()
    shuffled_balls()
    harness()
