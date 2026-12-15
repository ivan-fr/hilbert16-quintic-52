"""Unit tests for open return-bracket pair classification."""

import unittest
from python.pairs import classify


class PairChecks(unittest.TestCase):
    def test_open_endpoint(self):
        self.assertEqual(classify(("Cap", 1, 2), ("Cap", 2, 3)), "touch")

    def test_remote_disjoint(self):
        self.assertEqual(classify(("Remote", 1, 2), ("Remote", 3, 4)), "remote")
        self.assertEqual(classify(("Cap", 37, 60), ("Remote", 1, 2)), "scale")

    def test_overlap(self):
        a = ("Pocket", -3, -1)
        self.assertEqual(classify(a, ("Outer", -2, -1)), "rectangle")
        for b in [
            ("Pocket", -2, -1),
            ("Merged", -2, -1),
            ("Outer", -2, 1),
            ("Outer", -2, -2),
        ]:
            with self.subTest(b=b), self.assertRaises(ValueError):
                classify(a, b)


if __name__ == "__main__":
    unittest.main()
