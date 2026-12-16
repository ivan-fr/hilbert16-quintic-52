import Input
import FixedData
import RationalField
import Slope
import Pairs

namespace Fixed
set_option maxHeartbeats 16000000
set_option maxRecDepth 16384

-- Express all 52 enlarged energy ranges in units of 10^-224.
def innerData : List (Nat × Int × Int × Int) :=
  levels.zipIdx.flatMap fun (xs, f) =>
    (xs.zip xs.tail).map fun (a, b) => (f, a.1, b.1, b.2)

def expectedIndex : List Nat :=
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22,
   24, 25, 26, 27, 28, 30, 31, 33]

def expand (c : Nat × Nat × Int × Int) : Int × Int :=
  let (_, f, h, w) := c
  -- centers are scaled by 10^90; Far has factor 10^72 -> 10^(224 - 90 + 72) = 10^206; others 10^134.
  let k : Int := if f == 4 then 10^206 else 10^134
  ((h - 2 * w) * k, (h + 2 * w) * k)

def checkCenter : Bool :=
  (centers.zip innerData).all fun (c, (g, l, h, _)) =>
    let (_, f, _, w) := c
    let (a, b) := expand c
    -- levels are scaled by 10^18, published by 10^224 -> factor 10^206.
    decide (g = f ∧ 10^66 < w ∧ 10 * w < 11 * 10^71 ∧ l * 10^206 < a ∧ b < h * 10^206)

def fixed : List (Nat × Nat × Int × Int × Int) :=
  (centers.zip innerData).zipIdx.map fun ((c, (f, _, _, s)), i) =>
    let (l, h) := expand c
    (i + 1, f, l, h, s)

-- Remote enlarged strips X_* in [r_j - 0.02, r_j + 0.02], E = -h^2 * X_*^2.
-- Since remote[22]! = h * 10^110, remote[22]!^2 * (rn +- 2)^2 is exact in units of 10^-224.
def remoteRows : List (Nat × Nat × Int × Int × Int) :=
  let hSq := remote[22]! ^ 2
  rootNums.zipIdx.map fun (rn, i) =>
    (31 + i, 5, -hSq * (rn + 2)^2, -hSq * (rn - 2)^2, if i % 2 == 0 then (-1 : Int) else 1)

def strips : List (Nat × Nat × Int × Int × Int) := fixed ++ remoteRows
def signs : List Int := strips.map fun (_, _, _, _, s) => s

theorem stability :
    triple = [1, 0, 10^120] ∧
    centers.length = 30 ∧ innerData.length = 30 ∧ centers.map (·.1) = expectedIndex ∧
    checkCenter = true ∧ strips = published ∧ strips.length = 52 ∧
    signs.count (-1) = 26 ∧ signs.count 1 = 26 := by decide +kernel

def pairs : List ((Separation.Band × Nat) × (Separation.Band × Nat)) :=
  Separation.pairs (strips.map fun (i, f, a, b, _) => (Separation.Band.mk f a b, i))

def kind (a b : Separation.Band) : Nat :=
  if a.family < 5 ∧ b.family = 5 then 1
  else if a.hi < b.lo ∨ b.hi < a.lo then 0 else 2

def codes : List Nat := pairs.map fun ((a, _), (b, _)) => kind a b

theorem separation :
    (strips.all fun (_, _, a, b, _) => decide (a < b)) = true ∧
    codes.length = 1326 ∧ codes.count 0 = 666 ∧ codes.count 1 = 660 ∧
    codes.all (· < 2) = true ∧
    3 * 101 * 10^18 * 10^219 < 10^240 ∧ 100 < 32 * 10^219 := by decide +kernel

def rBase : Int := 10^90
def rRem : Int := 10^110
def normAbs (l : List Int) : Int := (l.map Int.natAbs).sum

-- Exact rational bounds on Scale-1 collars, Scale-2 polar chart, harmonic norms,
-- rationalization error |tau| < 13 * 10^-220, and perturbation budgets.
theorem charts :
    4 * rBase < 100 * params[3]! ∧
    16 * rRem < 100 * remote[22]! ∧ 100 * remote[22]! < 17 * rRem ∧
    2 * normAbs (remote.take 6) < rRem ∧
    10 * normAbs ((remote.drop 6).take 7) < rRem ∧
    normAbs ((remote.drop 13).take 4) < 4 * rRem ∧
    normAbs ((remote.drop 17).take 5) < 2 * rRem ∧
    2 * (12 * 29 * 10^2 + 6 * 6 * 10 + 4) * 10^12 < 10^17 ∧
    2 * (12 * 29 * 101^2 + 6 * 6 * 101 + 4) * 10^8 < 10^17 ∧
    500 * 5 * 202 < 10^6 ∧ 44 * 10^17 < 10^20 ∧
    -- Scale-1 quintic perturbation on |xi|_inf <= 101 (|U_r xi| <= 202):
    404^5 < 2 * 10^13 ∧ 404^6 < 10^16 ∧ 4 * 404^3 < 3 * 10^8 ∧ 2 * 404^4 < 6 * 10^10 ∧
    (10^12 * 10^138 + 10^14 + 10^11 * 10^18) * 10^80 < 10^240 ∧
    -- Scale-2 polar chart (X_* in [0.99, 6.01], 0.32 < r < 1.30):
    32^2 * 100 * rRem < 8^2 * 99 * remote[22]! * 100 ∧
    remote[22]! * 601 * 125^2 < 130^2 * 100 * rRem ∧
    remote[22]!^2 * 99^2 * 1000 > 25 * 100^2 * rRem^2 ∧
    -- Scale-2 lower-degree + rationalization budgets (< 10^-80 total form, < 10^-200 density):
    (10^5 * 10^120 + 10^4 + 4000 * 13 * 10^140 + 20 * 13 * 10^20) * 10^80 < 10^240 ∧
    (10^3 + 100 * 13 * 10^20) * 10^200 < 10^240 := by decide +kernel

-- Multiply drift and the two normalized return errors by 10^120.
def drift : Nat := 4 * 10^16
def disp : Nat := 10^6 * (2 * 10^40 + 10^17 * drift)
def logErr : Nat := 10^6 * (2 * 10^48 + 10^36 * drift + 2 * 10^18 * 10^17)

theorem transfer :
    2 * 10^8 * 10^8 < 10^17 ∧ 2 * 10^8 * (10^16 + 10^27) < 10^36 ∧
    2 * 10^18 < 10^120 ∧ drift < 10^96 ∧ disp < 10^47 ∧ logErr < 10^60 ∧
    -- Fixed-scale multiplier bound |log mu| > 10^-163 (from |I_0'| > 10^-39, m_trav <= 2000):
    10^81 > 2000 * 10^77 + logErr ∧
    -- Remote-scale multiplier bound |log mu| > 10^-171 (from |I_0'| > 10^-46, m_trav = 1):
    10^74 > 10^69 + logErr := by decide +kernel

-- Exact integer/rational verification of Scale-1 quintic perturbation and persistence bounds
-- on |xi|_inf <= 101 (lambda in {1, 10^-18}, delta = 10^-240, eps = 10^-120):
--   |alpha - alpha_0| < 10^-89 < 10^-80, |D - D_0| < 10^-210 < 10^-80,
--   |grad(D - D_0)| < 10^-210 < 10^-80, and |log mu| > 10^-163.
theorem scale1Transfer :
    2 * normAbs (remote.take 6) < rRem ∧
    10 * normAbs ((remote.drop 6).take 7) < rRem ∧
    normAbs ((remote.drop 13).take 4) < 4 * rRem ∧
    normAbs ((remote.drop 17).take 5) < 2 * rRem ∧
    -- Polynomial envelopes on |U_r xi|_inf <= 202:
    404^5 < 2 * 10^13 ∧ 404^6 < 10^16 ∧ 4 * 404^3 < 3 * 10^8 ∧ 2 * 404^4 < 6 * 10^10 ∧
    -- |alpha - alpha_0| < 10^-102 * 10^12 + 10^-324 * 10^14 + 10^-222 * 10^11 < 10^-89 < 10^-80:
    10^234 + 10^14 + 10^113 < 10^235 ∧ (10^235 : Nat) < 10^244 ∧
    -- |D - D_0| < 2 * 10^-222 * 3 * 10^8 + 2 * 10^-444 * 6 * 10^10 < 10^-210 < 10^-80:
    6 * 10^230 + 12 * 10^10 < 10^234 ∧ (10^234 : Nat) < 10^364 ∧
    -- |grad(D - D_0)| < 2 * 10^-222 * 10^6 + 2 * 10^-444 * 10^8 < 10^-210 < 10^-80:
    2 * 10^228 + 2 * 10^8 < 10^234 ∧
    -- Primitive Floquet multiplier lower bound |log mu| > 10^-163:
    10^81 > 2000 * 10^77 + logErr := by decide +kernel

-- Exact integer/rational verification of the corrected Scale-2 transfer bounds on |z|_inf <= 1.3:
--   |tau| < 13 * 10^-220, |grad chi| < 6 * 10^-216 < 10^-215, |alpha_nonex| < 10^-215,
--   |alpha - alpha_0| <= |alpha_nonex| + eps^-1 |grad chi| < 10^-95 < 10^-80,
--   |D - D_0| < 10^-210 < 10^-80, |grad(D - D_0)| < 10^-210 < 10^-80;
--   direct Theorem 3.1 error (< 10^-73, < 10^-60) is far below smallest face (1.491e-48) and slope;
--   exact-differential cancellation sharpens return-map error to < 10^-110 (disp) and < 10^-108 (mult).
def bSharp : Nat := 2 * 7 * 2 * 100
def kSharp : Nat := 200 * 10
def kESharp : Nat := 400 * 10 * 10 + 200 * 10 * 30
def bFormSharp : Nat := 10 * 100

theorem scale2Transfer :
    -- Rationalization 1/5 < r_d < 1/4, 0 < d - r_d^2 < 10^-220, |tau| < (25/2)*10^-220 < 13*10^-220:
    20 * sqrtDRat > 4 * (10^220 : Int) ∧ 4 * sqrtDRat < (10^220 : Int) ∧
    0 < params[3]! * (10^350 : Int) - sqrtDRat^2 ∧
    params[3]! * (10^350 : Int) - sqrtDRat^2 < (10^220 : Int) ∧
    (25 : Nat) < 2 * 13 ∧
    -- |grad chi| < 6 * 10^-216 < 10^-215 (scaled by 10^480):
    10^245 + 10^4 + 52000 * 10^260 < 6 * 10^264 ∧ (6 * 10^264 : Nat) < 10^265 ∧
    -- |alpha_nonex| < 10^-215 (scaled by 10^240):
    10^4 + 260 * 10^20 < 10^25 ∧
    -- |alpha - alpha_0| <= |alpha_nonex| + eps^-1 * |grad chi| < 10^-95 < 10^-80 (scaled by 10^215):
    1 + 6 * 10^119 < 10^120 ∧ (10^120 : Nat) < 10^135 ∧
    -- |D - D_0|, |grad(D - D_0)| < 10^-210 < 10^-80 (scaled by 10^240):
    10^3 + 100 * 13 * 10^20 < 10^30 ∧ (10^30 : Nat) < 10^160 ∧
    -- Direct Theorem 3.1 bounds (< 10^-73, < 10^-60) << smallest remote face (> 10^-48) & slope (> 1.7e-46):
    disp < 10^47 ∧ logErr < 10^60 ∧
    26 * 27 * 1491 > 1000000 ∧ 26 * 6633 > 170000 ∧
    -- Sharpened Scale-2 return-map displacement (< 10^-110) and multiplier (< 10^-108) errors:
    7 * (2 + kSharp * bSharp * 10^95) < 10^105 ∧
    7 * (10 + kESharp * bSharp * 10^90 + 2 * bFormSharp * kSharp * 10^90) < 10^102 := by
  decide +kernel

end Fixed
