"""Independent checks for the output, including the strict unit threshold."""

import json
import unittest
from fractions import Fraction as Q
from itertools import combinations
from pathlib import Path

from realize import read_points, solve
from verify import verify

HERE = Path(__file__).resolve().parent


def ds(x, y):
    return (x[0] - y[0]) ** 2 + (x[1] - y[1]) ** 2


class CertificateTests(unittest.TestCase):
    def check(self, a, b):
        p, q = solve(a, b)
        self.assertEqual((len(p), len(q)), (len(a), len(b)))
        for c in (p, q):
            for x, y in combinations(c, 2):
                self.assertLessEqual(ds(x, y), 1)
        for i, x in enumerate(a):
            for j, y in enumerate(b):
                self.assertEqual(ds(x, y) <= 1, ds(p[i], q[j]) > 1)

    def test_unit(self):
        d = json.loads((HERE / "example.json").read_text())
        a, b = map(read_points, (d["A"], d["B"]))
        self.check(a, b)
        self.check(b, a)
        self.check(a[:5], b)
        self.check([], b)

    def test_all_far_or_all_near(self):
        self.check([(Q(0), Q(0))], [(Q(3), Q(2))])
        self.check([(Q(0), Q(0))], [(Q(0), Q(1, 3))])

    def test_repeated_rows(self):
        self.check(
            [(Q(0), Q(i, 20)) for i in range(12)], [(Q(3), Q(i, 20)) for i in range(14)]
        )

    def test_bad_input(self):
        with self.assertRaises(ValueError):
            read_points([[0, 0], [1, 1]])
        with self.assertRaises(ValueError):
            read_points([[0.5, 0]])
        with self.assertRaises(ValueError):
            solve([(0, 0)], [(0, 0)])

    def test_incomplete_atlas(self):
        tables = json.loads((HERE / "atlas5.json").read_text())
        tables.popitem()
        with self.assertRaises(ValueError):
            verify(5, tables)

    def test_wrong_sign(self):
        tables = json.loads((HERE / "atlas6.json").read_text())
        next(iter(tables.values()))[2]["0"] = [0, 0]
        with self.assertRaises(ValueError):
            verify(6, tables)


if __name__ == "__main__":
    unittest.main()
