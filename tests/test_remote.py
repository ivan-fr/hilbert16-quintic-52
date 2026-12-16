"""Rejection tests for the 44 remote quintic strip face bounds."""

import unittest
from pathlib import Path
from python.pairs import classify
from python.remote import R, SCALE, check_row, nodes, radius, read


class RemoteTests(unittest.TestCase):
    def test_radius(self):
        r = radius(R(1), R(0), R(0))
        self.assertTrue(r.a < 1 and r.b > 1)
        with self.assertRaises((AssertionError, ValueError)):
            radius(R(["0.99", "1.01"]), R(0), R(0))

    def test_invalid_spacing_and_harmonics(self):
        v = read("remote_h5.txt")
        for idx, value in [(22, 0), (22, 1), (0, 3), (6, 2), (13, 10), (17, 10)]:
            w = v.copy()
            w[idx] = R(value)
            with self.assertRaises(AssertionError):
                next(nodes(read("params.txt"), w))

    def test_tampered_bounds(self):
        row = tuple(
            map(int, Path("data/bounds_h5.tsv").read_text(encoding="utf-8").splitlines()[0].split())
        )
        j, a, b = row
        x = R(a + b) / (2 * SCALE)
        check_row(0, x, row)
        for bad in [(1, a, b), (j, a, b + 1), (j, a + 1, b + 1), (j, -b, -a), (j, 0, 1)]:
            with self.assertRaises(AssertionError):
                check_row(0, x, bad)

    def test_scale_and_remote_classification(self):
        r1 = ("Remote", 1, 2)
        r2 = ("Remote", 3, 4)
        self.assertEqual(classify(r1, ("Cap", 60, 110)), "scale")
        self.assertEqual(classify(r1, r2), "remote")
        with self.assertRaises(ValueError):
            classify(r1, ("Remote", 2, 4))


if __name__ == "__main__":
    unittest.main()
