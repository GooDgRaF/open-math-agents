"""Check the 5- and 6-row score certificates with integers only.

Usage: python -I -B verify.py [5 | 6]. No imports from the search programs.
"""

import json
import sys
from itertools import combinations, permutations
from pathlib import Path


def require(ok):
    if not ok:
        raise ValueError("invalid certificate")


def bits(s):
    while s:
        b = s & -s
        yield b.bit_length() - 1
        s -= b


def cliques(adj):
    # Enumerate every maximal clique by branching on a pivot or its non-neighbours.
    def visit(selected, possible, earlier):
        if not possible:
            if not earlier:
                yield selected
            return
        pivot = max(
            bits(possible | earlier), key=lambda v: (adj[v] & possible).bit_count()
        )
        for v in bits(possible & ~adj[pivot]):
            yield from visit(selected | (1 << v), possible & adj[v], earlier & adj[v])
            possible ^= 1 << v
            earlier |= 1 << v

    yield from visit(0, (1 << len(adj)) - 1, 0)


def verify(n, atlas):
    N = 1 << n
    # A column is the mask of its close rows. Both constant columns are included.
    good = []
    margin = None
    for code, (u, a, pairs) in atlas.items():
        masks = int(code) | 1 | (1 << (N - 1))
        require(len(u) == len(a) == n and masks.bit_length() == N)
        require(all(type(x) == int for x in u + a))
        if n == 6:
            require(max(map(abs, u)) <= 40 and max(map(abs, a)) <= 62000)
        for m in bits(masks):
            v, b = pairs[str(m)]
            require(type(v) == type(b) == int)
            if n == 6:
                require(abs(v) <= 20000 and abs(b) <= 400000)
            for i in range(n):
                s = (a[i] + b + u[i] * v) * (1 if m >> i & 1 else -1)
                require(s > 0)
                margin = min(margin, s) if margin is not None else s
        good.append(masks)
    # For every pair of masks list the arrows which have to agree.
    tests = []
    for a, b in combinations(range(N), 2):
        arrows = sum(1 << (n * i + j) for i in bits(a & ~b) for j in bits(b & ~a))
        if arrows.bit_count() > 1:
            tests.append((a, b, arrows))

    def compatible(t):
        adj = [((1 << N) - 1) ^ (1 << i) for i in range(N)]
        for i, j, e in tests:
            if t & e and e & ~t:
                adj[i] ^= 1 << j
                adj[j] ^= 1 << i
        return adj

    # The complete list for the natural order has an integer witness for every member.
    T = sum(1 << (i * n + j) for i, j in combinations(range(n), 2))
    require(set(good) == set(cliques(compatible(T))))
    incidence = [
        sum(1 << k for k, s in enumerate(good) if s >> i & 1) for i in range(N)
    ]
    perms = list(permutations(range(n)))
    # Simultaneous reversal of every arrow preserves the compatibility graph.
    ranks = [p for p in perms if p[0] < p[1]]
    images = [[sum(1 << p[i] for i in bits(m)) for m in range(N)] for p in ranks]
    agree = {}
    for a, b, arrows in tests:
        ok = 0
        for k, p in enumerate(ranks):
            l = [p[i] for i in bits(a & ~b)]
            r = [p[i] for i in bits(b & ~a)]
            if max(l) < min(r) or max(r) < min(l):
                ok |= 1 << k
        agree[a, b] = ok
    edges = list(combinations(range(n), 2))
    all_arrows = T | sum(1 << (n * j + i) for i, j in edges)
    seen = set()
    checked = cases = 0
    for code in range(1 << len(edges)):
        directed = [
            (i, j) if code >> k & 1 else (j, i) for k, (i, j) in enumerate(edges)
        ]
        t = sum(1 << (n * i + j) for i, j in directed)
        if t in seen:
            continue
        cases += 1
        for p in perms:
            image = sum(1 << (n * p[i] + p[j]) for i, j in directed)
            seen.update([image, image ^ all_arrows])
        for family in cliques(compatible(t)):
            checked += 1
            orders = (1 << len(ranks)) - 1
            for pair in combinations(bits(family), 2):
                if pair in agree:
                    orders &= agree[pair]
            require(orders != 0)
            p = images[(orders & -orders).bit_length() - 1]
            tables = (1 << len(good)) - 1
            for i in bits(family):
                tables &= incidence[p[i]]
            require(tables != 0)
    require(len(seen) == 1 << len(edges))
    print(
        f"PASS n={n} tournaments={len(seen)} representatives={cases} "
        f"maximal_families={checked} tables={len(good)} min_margin={margin}"
    )


if __name__ == "__main__":
    for n in [int(sys.argv[1])] if len(sys.argv) > 1 else [5, 6]:
        require(n in (5, 6))
        verify(n, json.loads(Path(__file__).with_name(f"atlas{n}.json").read_text()))
