from itertools import combinations


def bits(mask):
    while mask:
        b = mask & -mask
        yield b.bit_length() - 1
        mask ^= b


def graph(n, t):
    rows = [0] * n
    for k, (i, j) in enumerate(combinations(range(n), 2)):
        if t >> k & 1:
            rows[i] |= 1 << j
        else:
            rows[j] |= 1 << i
    N = 1 << n

    def same(a, b):
        return all(rows[i] & b == b for i in bits(a))

    ok = [0] * N
    for a, b in combinations(range(1, N - 1), 2):
        if same(a & ~b, b & ~a) or same(b & ~a, a & ~b):
            ok[a] |= 1 << b
            ok[b] |= 1 << a
    return ok


def families(g):
    def bk(r, p, x):
        if not p | x:
            yield r
            return
        u = max(bits(p | x), key=lambda i: (g[i] & p).bit_count())
        for v in bits(p & ~g[u]):
            yield from bk(r | (1 << v), p & g[v], x & g[v])
            p ^= 1 << v
            x |= 1 << v

    return bk(0, (1 << (len(g) - 1)) - 2, 0)
