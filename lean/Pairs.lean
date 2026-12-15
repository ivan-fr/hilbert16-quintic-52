import Input

namespace Separation
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

-- x and y in hundredths. The result is H multiplied by 100^4 * s^4.
def energy (x y : Int) : Int :=
  let s : Int := 10^90
  let p := params[0]!
  let k := params[1]!
  let g := params[2]!
  let d := params[3]!
  let u := params[4]!
  let v := params[5]!
  let b := params[6]!
  let a := y * s - p * x
  let q := a * (y * s - k * x) - d * s * x * x
  (10000 * (s * x * x - b * y * y) + 100 * (u * x^3 + v * x * x * y + s * y^3)) * s^3 -
    q^2 - (g * x * a)^2

-- Invert the quartic Bernstein evaluation matrix at i/4, clearing 36.
def edge (x y dx dy : Int) : Bool :=
  let a := energy x y
  let b := energy (x + dx) (y + dy)
  let c := energy (x + 2 * dx) (y + 2 * dy)
  let d := energy (x + 3 * dx) (y + 3 * dy)
  let e := energy (x + 4 * dx) (y + 4 * dy)
  [36 * a, -39 * a + 144 * b - 108 * c + 48 * d - 9 * e,
   26 * a - 128 * b + 240 * c - 128 * d + 26 * e,
   -9 * a + 48 * b - 108 * c + 144 * d - 39 * e, 36 * e].all (fun n => decide (0 ≤ n))

def boundary : Bool :=
  edge (-4) 0 0 3 && edge 4 0 0 3 && edge (-4) 12 2 0 &&
  edge (-4) 0 1 0 && edge 0 0 1 0 &&
  decide ((0 : Int) < 5 ∧ 5 < 7 ∧ 7 < 12 ∧ 12 < 85 ∧ 85 < 150)

theorem rectangle : boundary = true := by decide +kernel

structure Band where
  family : Nat
  lo : Int
  hi : Int

def brackets (f : Nat) : List (Int × Int) → List Band
  | a :: b :: xs => ⟨f, a.1, b.1⟩ :: brackets f (b :: xs)
  | _ => []

def inner : List Band := levels.zipIdx.flatMap fun (xs, f) => brackets f xs

-- Open remote brackets in t^2 = h * X_* (scaled by 100 * 10^110), X_* in (r_j - 0.01, r_j + 0.01).
def outer : List Band :=
  let h := remote[22]!
  rootNums.map fun rn => ⟨5, (rn - 1) * h, (rn + 1) * h⟩

def bands : List Band := inner ++ outer

def pairs : List (Band × Nat) → List ((Band × Nat) × (Band × Nat))
  | [] => []
  | a :: rest => rest.map (fun b => (a, b)) ++ pairs rest

-- Separation classes:
--   0 = gap (fixed-fixed disjoint energy)
--   1 = touch (fixed-fixed adjacent shared level)
--   2 = rectangle (Pocket vs Outer separated by barrier rectangle)
--   3 = scale (fixed vs remote)
--   4 = remote (remote vs remote disjoint energy)
--   5 = invalid
def reason (a b : Band) : Nat :=
  if a.family < 5 ∧ b.family = 5 then 3
  else if a.family = 5 ∧ b.family = 5 then
    if a.hi < b.lo ∨ b.hi < a.lo then 4 else 5
  else if a.hi < b.lo ∨ b.hi < a.lo then 0
  else if a.hi = b.lo ∨ b.hi = a.lo then 1
  else if a.family = 0 ∧ b.family = 1 ∧ a.hi < 0 ∧ b.hi < 0 then 2
  else 5

def codes : List Nat := (pairs bands.zipIdx).map fun ((a, _), (b, _)) => reason a b

theorem classification :
    bands.length = 52 ∧ bands.all (fun a => decide (a.lo < a.hi)) = true ∧
    codes.length = 1326 ∧ codes.count 0 = 381 ∧ codes.count 1 = 44 ∧
    codes.count 2 = 10 ∧ codes.count 3 = 660 ∧ codes.count 4 = 231 ∧
    codes.all (· < 5) = true := by decide +kernel

theorem pairCertificate : boundary = true ∧ codes.all (· < 5) = true :=
  ⟨rectangle, classification.2.2.2.2.2.2.2.2⟩

end Separation
