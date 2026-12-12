import json
import random
import sys

from scipy.optimize import linprog

from lines import witness
from order import bits, families, graph


def find(n, f, u):
    rows = []
    masks = list(bits(f))
    for k, m in enumerate(masks):
        for i in range(n):
            if not (m >> i) & 1:
                continue
            for j in range(n):
                if m >> j & 1:
                    continue
                r = [0] * (n + len(masks))
                r[i], r[j], r[n + k] = -1, 1, u[j] - u[i]
                rows.append(r)
    res = linprog(
        [0] * len(rows[0]),
        A_ub=rows,
        b_ub=[-1] * len(rows),
        bounds=(None, None),
        method="highs",
    )
    if not res.success:
        return
    a = [round(1000 * t) for t in res.x[:n]]
    p = {m: witness(u, a, m) for m in [0, *masks, (1 << n) - 1]}
    if all(p.values()):
        return [u, a, p]


if __name__ == "__main__":
    n = int(sys.argv[1])
    rng = random.Random(3241)
    with open(f"atlas{n}.json") as source:
        old = json.load(source)
    remaining = set(families(graph(n, 0))) - {int(k) for k in old}
    for _ in range(400):
        u = sorted(rng.sample(range(41), n))
        for f in list(remaining):
            r = find(n, f, u)
            if r:
                old[str(f)] = r
                remaining.remove(f)
        if not remaining:
            break
    print("missing", remaining)
    with open(f"atlas{n}.json", "w") as target:
        json.dump(old, target, sort_keys=True)
