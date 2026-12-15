import Input
import FixedData
import RationalData

namespace WitnessRational
set_option maxHeartbeats 16000000
set_option maxRecDepth 16384

def r : Int := 10^90
def rRem : Int := 10^110
def rq : Int := 10^220
def rShift : Int := 10^130
def Mq : Int := 60 * 10^1920
def epsDen : Int := 10^120
def delDen : Int := 10^240

-- In direction (1, t), U_r(1, t) = (r_d, t - p) scaled by rq = 10^220.
-- Returns (P_5 * rRem * rq^5, P_6 * rRem * rq^6, B_3 * rRem * rq^3, B_4 * rRem * rq^4).
def harmonics (t : Int) : Int × Int × Int × Int :=
  let z1 := sqrtDRat
  let z2 := (t * r - params[0]!) * rShift
  let t1 := z1^2
  let t2 := z2^2
  let l := t1 + t2
  let c2 := t1 - t2
  let s2 := 2 * z1 * z2
  let c3 := z1 * (t1 - 3 * t2)
  let s3 := z2 * (3 * t1 - t2)
  let c4 := t1^2 - 6 * t1 * t2 + t2^2
  let s4 := 4 * z1 * z2 * c2
  let c5 := z1 * (t1^2 - 10 * t1 * t2 + 5 * t2^2)
  let s5 := z2 * (5 * t1^2 - 10 * t1 * t2 + t2^2)
  let c6 := t1^3 - 15 * t1^2 * t2 + 15 * t1 * t2^2 - t2^3
  let s6 := 6 * t1^2 * z1 * z2 - 20 * t1 * z1 * t2 * z2 + 6 * z1 * t2^2 * z2
  let p5 := (remote[0]! * z1 + remote[1]! * z2) * l^2 +
            (remote[2]! * c3 + remote[3]! * s3) * l +
            (remote[4]! * c5 + remote[5]! * s5)
  let p6 := remote[6]! * l^3 +
            (remote[7]! * c2 + remote[8]! * s2) * l^2 +
            (remote[9]! * c4 + remote[10]! * s4) * l +
            (remote[11]! * c6 + remote[12]! * s6)
  let b3 := (remote[13]! * z1 + remote[14]! * z2) * l +
            (remote[15]! * c3 + remote[16]! * s3)
  let b4 := remote[17]! * l^2 +
            (remote[18]! * c2 + remote[19]! * s2) * l +
            (remote[20]! * c4 + remote[21]! * s4)
  (p5, p6, b3, b4)

-- Expected (x*g - y*f, f_x + g_y) at (1, t) for homogeneous degree m = 1..5, scaled by Mq.
def expected (m : Nat) (t : Int) : Int × Int :=
  let p := params[0]!
  let q := ((t * r - p) * (t * r - params[1]!) - params[3]! * r)^2 +
           (params[2]! * (t * r - p))^2
  let (P5, P6, B3, B4) := harmonics t
  let angular := match m with
    | 1 => 2 * (r - params[6]! * t^2) * (Mq / r)
    | 2 => 3 * (params[4]! + params[5]! * t + r * t^3) * (Mq / r)
    | 3 => -4 * q * (Mq / r^4)
    | 4 => 5 * P5 * (Mq / (delDen * rRem * rq^5))
    | _ => 6 * P6 * (Mq / (delDen^2 * rRem * rq^6))
  let density := match m with
    | 1 => params[12]! * (Mq / (epsDen * r))
    | 2 => (params[7]! + params[8]! * t) * (Mq / (epsDen * r))
    | 3 => (params[9]! + params[10]! * t + params[11]! * t^2) * (Mq / (epsDen * r))
    | 4 => 5 * B3 * (Mq / (4 * epsDen * delDen * rRem * rq^3))
    | _ => 6 * B4 * (Mq / (5 * epsDen * delDen^2 * rRem * rq^4))
  (angular, density)

def check (m : Nat) (t : Int) : Bool :=
  let sub := rationalTerms.filter fun (_, i, j, _) => i + j == m
  let sums := sub.map fun (n, i, j, a) =>
    let val := if n == 0 then -t^(j + 1) else t^j
    let dv := if n == 0 then Int.ofNat i * t^j else Int.ofNat j * t^(j - 1)
    (val * a, dv * a)
  ((sums.map (·.1)).sum, (sums.map (·.2)).sum) == expected m t

theorem coefficients :
    5 * sqrtDRat > rq ∧ 4 * sqrtDRat < rq ∧
    params[3]! * 10^350 > sqrtDRat^2 ∧
    params[3]! * 10^350 - sqrtDRat^2 < rq ∧
    rationalTerms.length = 40 ∧
    (rationalTerms.map fun (n, i, j, _) => (n, i, j)).Nodup ∧
    (rationalTerms.filter fun (_, i, j, _) => i + j == 5).length = 12 ∧
    (rationalTerms.all fun (n, i, j, a) => decide (n < 2 ∧ 1 ≤ i + j ∧ i + j ≤ 5 ∧ a ≠ 0)) = true ∧
    ([1, 2, 3, 4, 5].all fun m => ([0, 1, 2, 3, 4, 5, 6].all (check m))) = true := by
  decide +kernel

end WitnessRational
