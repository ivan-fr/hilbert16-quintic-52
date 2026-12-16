"""Unit and rejection tests for Scale-1 and Scale-2 transfer certification."""

from __future__ import annotations

from pathlib import Path
import unittest
from flint import arb, ctx
from python import transfer


class TransferTests(unittest.TestCase):
    def setUp(self):
        self.params_s = Path("data/params.txt").read_text(encoding="utf-8").split()
        self.rem_s = Path("data/remote_h5.txt").read_text(encoding="utf-8").split()
        self.rd_s = Path("data/sqrt_d_rat.txt").read_text(encoding="utf-8").strip()
        ctx.prec = 1024
        self.delta = arb("1e-240")
        self.eps = arb("1e-120")

    def test_scale1_and_scale2_certify(self):
        s1 = transfer.certify_scale1(self.params_s, self.rem_s, self.rd_s, self.delta, self.eps)
        self.assertTrue(s1["alpha_diff"] < arb("1e-89"))
        self.assertTrue(s1["D_diff"] < arb("1e-210"))
        self.assertTrue(s1["gD_diff"] < arb("1e-210"))

        collar = transfer.certify_scale2_collar(self.params_s, self.rem_s)
        self.assertEqual(int(float(collar["boxes"])), 131072)
        self.assertTrue(collar["r_min"] > arb("0.39"))
        self.assertTrue(collar["r_max"] < arb("1.25"))
        self.assertTrue(collar["denom_min"] > arb("1.5"))

        s2 = transfer.certify_scale2_forms(
            self.params_s, self.rem_s, self.rd_s, self.delta, self.eps, collar
        )
        # Confirm pointwise exact-differential magnitude at z=(1,0) exceeds 10^-110 while global bound < 10^-95 < 10^-80.
        self.assertTrue(s2["exact_diff_10"] > arb("1e-110"))
        self.assertTrue(s2["alpha_diff"] < arb("1e-95"))
        self.assertTrue(s2["disp_direct"] < arb("1e-73"))
        self.assertTrue(s2["mult_direct"] < arb("1e-60"))
        self.assertTrue(s2["disp_sharp"] < arb("1e-110"))
        self.assertTrue(s2["mult_sharp"] < arb("1e-108"))

    def test_rejects_bad_delta_on_scale1(self):
        with self.assertRaises(AssertionError):
            transfer.certify_scale1(self.params_s, self.rem_s, self.rd_s, arb("1e-100"), self.eps)

    def test_rejects_coarse_rd_on_scale2(self):
        collar = transfer.certify_scale2_collar(self.params_s, self.rem_s)
        bad_rd = self.rd_s[:50]
        with self.assertRaises(AssertionError):
            transfer.certify_scale2_forms(
                self.params_s, self.rem_s, bad_rd, self.delta, self.eps, collar
            )


if __name__ == "__main__":
    unittest.main()
