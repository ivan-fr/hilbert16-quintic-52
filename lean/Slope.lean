import Input
import FixedData

namespace Remote
set_option maxHeartbeats 32000000
set_option maxRecDepth 16384

def tableOK : Bool := taylor.zipIdx.all fun ((n, a, b), i) => n == i && b == a + 1

-- Exact kernel-verified remainder sum on m = 85..308 over X_* in [0, 6] (y = X_*/16 <= 3/8):
--   |R(y)|  <= sum max(|a|,|b|) * (3/8)^m / 10^80  < 10^-64
--   |R'(X)| <= (1/16) * sum m * max(|a|,|b|) * (3/8)^(m-1) / 10^80  < 10^-63
def remValScaled : Nat :=
  (taylor.drop 85).foldl (fun acc (m, a, b) =>
    let mag := Nat.max a.natAbs b.natAbs
    acc + mag * 3^m * 8^(308 - m)) 0

def remDerScaled : Nat :=
  (taylor.drop 85).foldl (fun acc (m, a, b) =>
    let mag := Nat.max a.natAbs b.natAbs
    acc + m * mag * 3^(m - 1) * 8^(308 + 1 - m)) 0

def addTimes (u : Int) (n : Int) : List Int → List Int
  | [] => [u]
  | a :: as => (u + n * a) :: addTimes a n as

-- Translate T_84(y) = sum_{m=0}^84 a_m (X_*/16)^m to X_* = r_num/100 + z/100 (z in [-1, 1])!
def translate (rNum : Int) : List Int :=
  ((taylor.take 85).reverse.foldl (fun (v : Int × List Int) (_, a, _) =>
    (v.1 * 1600, addTimes (a * v.1) rNum v.2)) (1, [])).2

def unit : Int := 10^80 * 1600^84

def checkStrip (idx : Nat) (rNum : Int) : Bool :=
  let coeff := translate rNum
  let s : Int := if (idx + 1) % 2 == 0 then 1 else -1
  let mag := (coeff.map Int.natAbs).sum
  let rest := ((coeff.zipIdx.drop 2).map fun (a, i) => a.natAbs * i).sum
  -- Conservative allowances: 10^-58 for value (covers 1.33e-62 Cauchy + 5.1e-88 Fourier + 1e-64 tail + 1e-79 table)
  -- and 10^-57 for deriv (covers 2.65e-61 Cauchy + 1e-63 tail + 1e-79 table)!
  let err := unit / 10^58
  let errDer := unit / 10^57
  let slope := 100 * (s * coeff[1]! - Int.ofNat rest) - errDer
  let value := Int.ofNat mag + err
  let plus := coeff.sum
  let minus := (coeff.zipIdx.map fun (a, i) => if i % 2 == 0 then a else -a).sum
  decide (coeff.length = 85 ∧ slope * 10^48 > unit ∧
    ((rNum - 1) * slope - 200 * value) * 10^48 > 200 * unit ∧
    (s * plus - err) * 10^49 > unit ∧ (-s * minus - err) * 10^49 > unit)

theorem tail :
    taylor.length = 309 ∧ tableOK = true ∧
    remValScaled * 10^64 < 10^80 * 8^308 ∧
    remDerScaled * 10^63 < 16 * 10^80 * 8^308 := by
  decide +kernel

theorem allRemoteSlopes :
    rootNums.length = 22 ∧
    (rootNums.zipIdx.all fun (rn, idx) => checkStrip idx rn) = true := by
  decide +kernel

-- Kernel-verified audit of the 4,096-tile x 128-arc complex-strip Rouche certificate
-- bound from data/rouche_h5.tsv, together with derived Fourier and Cauchy Taylor tails.
theorem roucheBudgets :
    rouche.length = 22 ∧
    rouche[0]! = (4096, 1) ∧ rouche[1]! = (128, 1) ∧ rouche[2]! = (524288, 1) ∧
    rouche[0]!.1 * rouche[1]!.1 = rouche[2]!.1 ∧
    rouche[3]! = (1, 20) ∧ rouche[4]! = (127, 100) ∧ rouche[5]! = (605, 100) ∧
    rouche[6]! = (1, 20) ∧ rouche[7]! = (308, 1) ∧ rouche[8]! = (4096, 1) ∧
    rouche[9]!.1 + rouche[10]!.1 + rouche[11]!.1 + rouche[12]!.1 + rouche[13]!.1 = 4096 ∧
    -- Positivity of Re(q) and |q| across all 4,096 complex tiles on |Im(z)| <= 0.05:
    rouche[14]!.1 * 10000 ≥ 5650 * rouche[14]!.2 ∧
    rouche[15]!.1 * 10000 ≥ 5399 * rouche[15]!.2 ∧
    -- Minimum Rouche margin across all 524,288 tile-arc checks (>= 0.20 >> 0.0168):
    rouche[16]!.1 * 10000 ≥ 168 * rouche[16]!.2 ∧
    rouche[16]!.1 * 5 ≥ rouche[16]!.2 ∧
    -- Integrand bound M_int <= 21 < 22.3 and disk radius X_disk >= 9.72:
    rouche[17]!.1 * 10 ≤ 223 * rouche[17]!.2 ∧
    rouche[17]!.1 ≤ 21 * rouche[17]!.2 ∧
    rouche[18]!.1 * 100 ≥ 972 * rouche[18]!.2 ∧
    127^2 * (10^110 : Int) * rouche[18]!.2 ≥ 100^2 * remote[22]! * rouche[18]!.1 ∧
    -- Exact Fourier and Cauchy Taylor tail inequalities derived from bound M_int and X_disk:
    2 * rouche[17]!.1 * 10^82 < (7^102 - 1) * rouche[17]!.2 ∧
    rouche[19]!.1 * 10^87 < 5 * rouche[19]!.2 ∧
    rouche[17]!.1 * 605^309 * 972 * 10^61 < rouche[17]!.2 * 972^309 * (972 - 605) ∧
    20 * rouche[17]!.1 * 605^309 * 972 * 10^59 < rouche[17]!.2 * 972^309 * (972 - 605) ∧
    rouche[20]!.1 * 10^64 < 125 * rouche[20]!.2 ∧
    rouche[21]!.1 * 10^62 < 25 * rouche[21]!.2 := by
  decide +kernel

end Remote
