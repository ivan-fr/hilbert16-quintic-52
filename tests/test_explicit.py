"""Rejection tests for the 52-cycle quintic explicit certificate."""

import unittest
from fractions import Fraction as Q
from flint import ctx
from python import disk, explicit, field_rational


class ExplicitQuinticTests(unittest.TestCase):
    def test_exact_rational_field(self):
        field_rational.check_rational(
            field_rational.read_rational_field(field_rational.rows("field_rational_h5.tsv"))
        )

    def test_coefficient_tampering(self):
        rows = field_rational.rows("field_rational_h5.tsv")
        # First non-comment row is rows[1]: [comp, i, j, num, den]
        rows[1][3] = str(int(rows[1][3]) + 1)
        with self.assertRaises(AssertionError):
            field_rational.check_rational(field_rational.read_rational_field(rows))

    def test_duplicate_monomial(self):
        rows = field_rational.rows("field_rational_h5.tsv")
        rows[-1] = rows[1]
        with self.assertRaises(AssertionError):
            field_rational.read_rational_field(rows)

    def test_bad_parameters(self):
        for d, e, f in [
            ("1e-240", "0", "0"),
            ("1e-240", "1e-90", "1e-120"),
            ("1e-100", "0", "1e-120"),
            ("1e-240", "0", "1e-60"),
        ]:
            with self.assertRaises(AssertionError):
                explicit.budgets(Q(d), Q(e), Q(f))

    def test_interval_failure(self):
        table = [int(a) for _, a, _ in field_rational.rows("taylor_h5.tsv")]
        with ctx.workprec(512):
            disk.intervals(table)
            table[0] += 10**35
            with self.assertRaises(AssertionError):
                disk.intervals(table)

    def test_overlapping_enlarged_strips(self):
        with self.assertRaises(AssertionError):
            explicit.classification([1, "Pocket", -2, -1, ""], [2, "Outer", -1, 0, ""])


if __name__ == "__main__":
    unittest.main()
