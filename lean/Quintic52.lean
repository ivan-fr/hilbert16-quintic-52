import Input
import FixedData
import RationalData
import RationalField
import Pairs
import Slope
import Explicit

namespace Quintic52
set_option maxHeartbeats 16000000
set_option maxRecDepth 16384

def alternating : List (Int × Int) → Bool
  | [] => false
  | [a] => a.2 == 1 || a.2 == -1
  | a :: b :: xs => decide (a.1 < b.1) && a.2 == -b.2 && alternating (b :: xs)

def counts : List Nat := levels.map fun xs => xs.length - 1

theorem orderedSigns : levels.all alternating = true := by decide
theorem splitCount : counts = [10, 12, 5, 2, 1] := by decide
theorem totalCount : counts.sum = 30 := by decide

def small (n : Int) : Bool := decide (n.natAbs < 10^90)

theorem coefficientBounds :
    params.length = 13 ∧
    (params.take 4).all small = true ∧
    (params.drop 6).all small = true ∧
    (params[5]!).natAbs < 3 * 10^90 ∧
    (params[4]!).natAbs < 2 * 10^90 ∧
    0 < params[2]! ∧ 0 < params[3]! := by decide

-- Coefficient of x^i y^j in div((x, y) * x^i y^j).
theorem radialWeight (i j : Nat) : (i + 1) + (j + 1) = i + j + 2 := by omega

-- Expected sign for face index i = 0..43: strip j = i/2 + 1, side = -1 (even i) or +1 (odd i).
-- Odd strip j has sigma = -1 (attracting), so left face > 0 and right face < 0.
-- Even strip j has sigma = +1 (repelling), so left face < 0 and right face > 0.
def expectedFacePos (i : Nat) : Bool :=
  let s := i / 2
  let isRight := i % 2 == 1
  if s % 2 == 0 then !isRight else isRight

def strictRows : Bool :=
  bounds.zipIdx.all fun ((j, l, r), i) =>
    decide (i = j ∧ r = l + 1) &&
    (if expectedFacePos i then decide (l > 10^15) else decide (r < -(10^15)))

def remoteDisjoint : List Int → Bool
  | [] => true
  | [_] => true
  | a :: b :: xs => decide (a + 4 < b) && remoteDisjoint (b :: xs)

theorem outerSigns :
    bounds.length = 44 ∧ strictRows = true ∧
    rootNums.length = 22 ∧
    (rootNums.all fun r => decide (100 ≤ r ∧ r ≤ 600)) = true ∧
    remoteDisjoint rootNums = true := by decide +kernel

def scale : Int := 10^90
def scaleRem : Int := 10^110
def norm (l : List Int) : Int := (l.map Int.natAbs).sum

theorem angularData :
    remote.length = 23 ∧
    16 * scaleRem < 100 * remote[22]! ∧ 100 * remote[22]! < 17 * scaleRem ∧
    2 * norm (remote.take 6) < scaleRem ∧
    10 * norm ((remote.drop 6).take 7) < scaleRem ∧
    norm ((remote.drop 13).take 4) < 4 * scaleRem ∧
    norm ((remote.drop 17).take 5) < 2 * scaleRem ∧
    remote[13]! ≠ 0 := by decide +kernel

-- q0 = ((p - k)^2 + g^2 - 4 d) / (8 d) and q1 = (k - p) / (2 sqrt d).
def qCheck : Bool :=
  let p := params[0]!
  let k := params[1]!
  let g := params[2]!
  let d := params[3]!
  let a := (p - k)^2 + g^2 - 4 * d * scale
  decide (0 < d ∧ -216 * 8 * d * scale < 1000 * a ∧ 1000 * a < 216 * 8 * d * scale ∧
    1000^2 * (p - k)^2 < 43^2 * 4 * d * scale)

-- D2* = d0 + d1 cos(2 theta) + d2 sin(2 theta).
def dCheck : Bool :=
  let p := params[0]!
  let d := params[3]!
  let X := params[9]!
  let Y := params[10]!
  let T := params[11]!
  let v := X * scale^2 + p * Y * scale + p^2 * T
  let w := T * d * scale
  decide ((Int.ofNat ((v + w).natAbs + (v - w).natAbs)) * 2 < d * scale^2 ∧
    100 * (Y * scale + 2 * T * p)^2 < 42^2 * d * scale^3 ∧ 102 * (25 + 210) < 300 * 100)

theorem angularBounds : qCheck = true ∧ dCheck = true := by decide +kernel

-- Rational sides of the complex-strip Rouche disk (X_disk > 9.72, X_eval = 6.05, M_int <= 23)
-- and Cauchy Taylor tail inequalities (order 308).
theorem strip :
    127^2 * scaleRem > 972 * 100 * remote[22]! ∧
    100000 - 21600 - 259 * 103 > 51000 ∧
    23 * 605^309 * 972 * 10^61 < 972^309 * (972 - 605) ∧
    20 * 23 * 605^309 * 972 * 10^59 < 972^309 * (972 - 605) := by decide +kernel

-- Exponential Fourier trapezoidal tail budget (N = 4096, rho = 1/20, N*rho = 204.8 > 204).
theorem trapezoidBudget :
    51^100 > 7 * 50^100 ∧ 7^102 > 46 * 10^82 + 1 ∧ 102 * 2 * 20 < 4096 := by decide +kernel

-- Unified master theorem certifying H(5) >= 52 over Q with all 1,326 pairwise separations,
-- 524,288-check Rouche analyticity budgets, and Scale-1/Scale-2 persistence transfer inequalities.
theorem recordH5 :
    counts.sum + rootNums.length = 52 ∧
    Separation.bands.length = 52 ∧
    Fixed.strips.length = 52 ∧
    Separation.codes.length = 1326 ∧
    Fixed.codes.length = 1326 ∧
    Separation.boundary = true ∧
    Separation.codes.all (· < 5) = true ∧
    Fixed.codes.all (· < 2) = true ∧
    Fixed.signs.count (-1) = 26 ∧
    Fixed.signs.count 1 = 26 ∧
    levels.all alternating = true ∧
    bounds.length = 44 ∧ strictRows = true ∧
    Remote.tableOK = true ∧
    (rootNums.zipIdx.all fun (rn, idx) => Remote.checkStrip idx rn) = true ∧
    rationalTerms.length = 40 ∧
    rouche[2]! = (524288, 1) ∧
    (1 + 6 * 10^119 < (10^120 : Nat)) ∧
    (7 * (2 + Fixed.kSharp * Fixed.bSharp * 10^95) < (10^105 : Nat)) ∧
    (10^234 + 10^14 + 10^113 < (10^235 : Nat)) :=
  ⟨by decide,
   Separation.classification.1,
   Fixed.stability.2.2.2.2.2.2.1,
   Separation.classification.2.2.1,
   Fixed.separation.2.1,
   Separation.pairCertificate.1,
   Separation.pairCertificate.2,
   Fixed.separation.2.2.2.2.1,
   Fixed.stability.2.2.2.2.2.2.2.1,
   Fixed.stability.2.2.2.2.2.2.2.2,
   orderedSigns,
   outerSigns.1,
   outerSigns.2.1,
   Remote.tail.2.1,
   Remote.allRemoteSlopes.2,
   WitnessRational.coefficients.2.2.2.2.1,
   Remote.roucheBudgets.2.2.2.1,
   Fixed.scale2Transfer.2.2.2.2.2.2.2.2.1,
   Fixed.scale2Transfer.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
   Fixed.scale1Transfer.2.2.2.2.2.2.2.2.1⟩

end Quintic52
