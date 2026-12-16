"""Unit and rejection tests for the 524,288-check complex-tile Rouche verifier."""

from __future__ import annotations

from pathlib import Path
import unittest
from python import rouche


class RoucheTests(unittest.TestCase):
    def test_matches_committed_certificate(self):
        rows = rouche.certify_rouche()
        expected = Path("data/rouche_h5.tsv").read_text(encoding="utf-8")
        self.assertEqual(rouche.format_rows(rows), expected)
        by_key = {k: (n, d) for k, n, d in rows}
        self.assertEqual(by_key["tiles"], (4096, 1))
        self.assertEqual(by_key["arcs_per_tile"], (128, 1))
        self.assertEqual(by_key["total_checks"], (524288, 1))

    def test_rejects_spurious_root_radius(self):
        # eta >= sqrt(2) encloses spurious roots {-1, i, -i} of w^4 - 1 = 0.
        with self.assertRaises(AssertionError):
            rouche.certify_rouche(eta_nums=(142,))

    def test_rejects_tiny_radius(self):
        # eta = 0.01 cannot dominate t_disk * |P5_tilde| + t_disk^2 * |P6_tilde|.
        with self.assertRaises(AssertionError):
            rouche.certify_rouche(eta_nums=(1,))


if __name__ == "__main__":
    unittest.main()
