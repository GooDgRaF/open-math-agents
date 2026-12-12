import json
import random
import sys
from itertools import combinations

from order import bits, families, graph


def family(u, a):
    n = len(u)
    events = sorted(
        ((a[i] - a[j]) / (u[j] - u[i]), i, j) for i, j in combinations(range(n), 2)
    )

    masks = [(1 << i) - 1 for i in range(n + 1)]
    pos = list(range(n))

    f = sum(1 << x for x in masks[1:-1])
    for _, i, j in events:
        k = pos[j]
        if pos[i] != k - 1:
            return 0
        masks[k] ^= (1 << i) | (1 << j)
        pos[i], pos[j] = k, k - 1
        f |= 1 << masks[k]
    return f


def witness(u, a, m):
    lo, hi = -100000, 100000
    for i in range(len(u)):
        if not (m >> i) & 1:
            continue
        for j in range(len(u)):
            if (m >> j) & 1:
                continue
            d = u[i] - u[j]
            t = 2 + a[j] - a[i]
            if d > 0:
                lo = max(lo, -((-t) // d))
            else:
                hi = min(hi, t // d)
    if lo <= hi:
        v = max(lo, min(0, hi))
        z = [x * v + y for x, y in zip(u, a)]
        left = max([t for j, t in enumerate(z) if not (m >> j) & 1], default=min(z) - 2)
        right = min([t for j, t in enumerate(z) if (m >> j) & 1], default=max(z) + 2)
        if right - left >= 2:
            return v, -(left + right) // 2


def build(n):
    rng = random.Random(242171)
    targets = set(families(graph(n, 0)))
    atlas = {}
    for k in range(800000):
        if k < 10000:
            u = list(range(n))
        else:
            u = sorted(rng.sample(range(14), n))
        a = [0] + [rng.randint(-14, 14) for _ in range(n - 1)]
        f = family(u, a)
        if f not in targets:
            continue
        for scale in [2, 4, 8, 16, 32]:
            U = [2 * i for i in u]
            A = [scale * i for i in a]
            pairs = {m: witness(U, A, m) for m in bits(f | 1 | (1 << ((1 << n) - 1)))}
            if all(pairs.values()):
                break
        else:
            continue
        assert all(
            (x * v + y + b > 0 if m >> i & 1 else x * v + y + b < 0)
            for m, (v, b) in pairs.items()
            for i, (x, y) in enumerate(zip(U, A))
        )
        atlas[f] = [U, A, pairs]
        targets.remove(f)
        if not targets:
            break
    print(n, len(atlas), len(targets), k)
    with open("atlas" + str(n) + ".json", "w") as out:
        json.dump(atlas, out, sort_keys=True)


if __name__ == "__main__":
    build(int(sys.argv[1]))
