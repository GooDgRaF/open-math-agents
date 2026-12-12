"""Construct a reversed configuration for two finite planar cliques.

Input is a JSON object {"A":[[x,y],...], "B":[[x,y],...]}. Use integers
or strings such as "3/7" or "0.25". The output uses rational strings in
the same order. Python 3.11+, standard library only.
"""

import json
import sys
from fractions import Fraction as Q
from itertools import combinations, permutations
from pathlib import Path


def dist2(p, q):
    return (p[0] - q[0]) ** 2 + (p[1] - q[1]) ** 2


def clique(pts):
    return all(dist2(x, y) <= 1 for x, y in combinations(pts, 2))


def read_points(raw):
    def number(x):
        if type(x) not in (int, str):
            raise ValueError("Use integers or rational strings for coordinates")
        return Q(x)

    if type(raw) is not list or any(
        type(row) is not list or len(row) != 2 for row in raw
    ):
        raise ValueError("Each set must be a list of coordinate pairs")
    pts = [(number(x), number(y)) for x, y in raw]
    if len(set(pts)) != len(pts) or not clique(pts):
        raise ValueError("Expected distinct points of diameter at most one")
    return pts


def compress(matrix):
    # Rows having the same set of neighbours can share an output point.
    ids = {}
    indices = [ids.setdefault(r, len(ids)) for r in matrix]
    return list(ids), indices


def templates(n):
    data = json.loads(Path(__file__).with_name(f"atlas{n}.json").read_text())
    return [
        (int(k) | 1 | (1 << ((1 << n) - 1)), u, a, pairs)
        for k, (u, a, pairs) in data.items()
    ]


def fit(rows):
    n = 5 if len(rows) <= 5 else 6
    if len(rows) > n:
        raise ValueError("More than six distinct rows and columns. No conclusion.")
    # Repeating a point pads the list without changing the geometric constraints.
    rows = rows + [rows[0]] * (n - len(rows))
    columns = list(zip(*rows))
    atlas = templates(n)
    for perm in permutations(range(n)):
        if perm[0] > perm[1]:
            continue
        masks = [sum(1 << perm[i] for i, b in enumerate(col) if b) for col in columns]
        family = sum(1 << m for m in set(masks))
        for cover, u, a, pairs in atlas:
            if family & ~cover:
                continue
            left = [(u[i], Q(u[i] ** 2 - a[i], 2)) for i in perm]
            right = []
            for m in masks:
                v, b = pairs[str(m)]
                right.append((-Q(v, 2), Q(4 * b - v * v, 8)))
            scale = max([1] + [abs(x) for pt in left + right for x in pt])
            eps = Q(1, 4 * scale)
            return (
                [(eps * x, eps**2 * y) for x, y in left],
                [(eps * x, 1 + eps**2 * y) for x, y in right],
            )
    raise ValueError("No score table found. Check the atlas and input.")


def solve(a, b):
    if set(a) & set(b):
        raise ValueError("Sets must be disjoint")
    if not a or not b:
        return a, b
    matrix = [tuple(dist2(x, y) <= 1 for y in b) for x in a]
    rows, idx = compress(matrix)
    cols, jdx = compress(zip(*matrix))
    if len(rows) <= len(cols):
        pts, B = fit(rows)
        A = [pts[i] for i in idx]
    else:
        pts, A = fit(cols)
        B = [pts[j] for j in jdx]
    if len(A) != len(a) or len(B) != len(b) or not clique(A) or not clique(B):
        raise ArithmeticError("Output diameter or size failed")
    for i, x in enumerate(A):
        for j, y in enumerate(B):
            if matrix[i][j] != (dist2(x, y) > 1):
                raise ArithmeticError("Cross distance was not reversed")
    return A, B


if __name__ == "__main__":
    obj = json.loads(
        Path(sys.argv[1]).read_text() if len(sys.argv) > 1 else sys.stdin.read()
    )
    A, B = solve(read_points(obj["A"]), read_points(obj["B"]))
    print(json.dumps({"A": A, "B": B}, default=str, indent=2))
