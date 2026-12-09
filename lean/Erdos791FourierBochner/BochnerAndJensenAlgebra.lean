namespace Erdos791FourierBochner

/-!
# Algebraic Core of Joint-Jensen Fourier-Bochner Duality (Choice-Free, Init-Only)

We prove over `Int` (clearing positive denominators across exact rational certificates):
1. The exact discrete Bochner double-sum identity for arbitrary finite lists of 2D phasors.
2. The complex-square norm identity `(C^2 - S^2)^2 + (2CS)^2 = (C^2 + S^2)^2`.
3. The exact 2D Cauchy-Schwarz phase bound (`p^2 + q^2 <= a^2`, `X^2 + Y^2 <= R^2` -> `pX + qY <= aR`).
4. The exact Minkowski / integral triangle inequality for arbitrary finite lists of 2D vectors.
5. Exact Young-tangent SOS upper bounds and concave-chord lower bounds for `h = 3` and `h = 4`.
-/

/-- Sum of first coordinates of a list of 2D integer vectors. -/
def sumX : List (Int × Int) → Int
  | [] => 0
  | (x, _) :: xs => x + sumX xs

/-- Sum of second coordinates of a list of 2D integer vectors. -/
def sumY : List (Int × Int) → Int
  | [] => 0
  | (_, y) :: xs => y + sumY xs

/-- Dot product of two 2D integer vectors. -/
def dot2 (u v : Int × Int) : Int :=
  u.1 * v.1 + u.2 * v.2

/-- Sum of dot products of a fixed vector `u` against a list `vs`. -/
def rowDot (u : Int × Int) : List (Int × Int) → Int
  | [] => 0
  | v :: vs => dot2 u v + rowDot u vs

/-- Double sum `∑_{u ∈ us} ∑_{v ∈ vs} (u.1 * v.1 + u.2 * v.2)`. -/
def doubleDot : List (Int × Int) → List (Int × Int) → Int
  | [], _ => 0
  | u :: us, vs => rowDot u vs + doubleDot us vs

/-- Exact row-sum factorization of `rowDot`. -/
theorem rowDot_eq (u : Int × Int) (vs : List (Int × Int)) :
    rowDot u vs = u.1 * sumX vs + u.2 * sumY vs := by
  induction vs with
  | nil =>
    simp [rowDot, sumX, sumY]
  | cons v vs ih =>
    simp only [rowDot, sumX, sumY, dot2, ih]
    have h1 : u.1 * (v.1 + sumX vs) = u.1 * v.1 + u.1 * sumX vs := Int.mul_add u.1 v.1 (sumX vs)
    have h2 : u.2 * (v.2 + sumY vs) = u.2 * v.2 + u.2 * sumY vs := Int.mul_add u.2 v.2 (sumY vs)
    omega

/-- Exact double-sum factorization: `doubleDot us vs = sumX us * sumX vs + sumY us * sumY vs`. -/
theorem doubleDot_eq (us vs : List (Int × Int)) :
    doubleDot us vs = sumX us * sumX vs + sumY us * sumY vs := by
  induction us with
  | nil =>
    simp [doubleDot, sumX, sumY]
  | cons u us ih =>
    have hrow := rowDot_eq u vs
    simp only [doubleDot, sumX, sumY, hrow, ih]
    have h1 : (u.1 + sumX us) * sumX vs = u.1 * sumX vs + sumX us * sumX vs := Int.add_mul u.1 (sumX us) (sumX vs)
    have h2 : (u.2 + sumY us) * sumY vs = u.2 * sumY vs + sumY us * sumY vs := Int.add_mul u.2 (sumY us) (sumY vs)
    omega

/-- Discrete Bochner identity for arbitrary finite phasor sets:
    `∑_{a,b} (cos(θ a)cos(θ b) + sin(θ a)sin(θ b)) = (∑ cos(θ a))^2 + (∑ sin(θ a))^2`. -/
theorem discrete_bochner_identity (us : List (Int × Int)) :
    doubleDot us us = sumX us * sumX us + sumY us * sumY us :=
  doubleDot_eq us us

/-- Exact complex-square norm identity: `|z^2|^2 = (|z|^2)^2` in integer coordinates. -/
theorem complex_square_norm_sq (c s : Int) :
    (c * c - s * s) * (c * c - s * s) + (2 * c * s) * (2 * c * s) =
      (c * c + s * s) * (c * c + s * s) := by
  have h1 : (c * c - s * s) * (c * c - s * s) =
      c * c * (c * c) - 2 * (c * c * (s * s)) + s * s * (s * s) := by
    have a1 := Int.sub_mul (c * c) (s * s) (c * c - s * s)
    have a2 := Int.mul_sub (c * c) (c * c) (s * s)
    have a3 := Int.mul_sub (s * s) (c * c) (s * s)
    have a4 : s * s * (c * c) = c * c * (s * s) := Int.mul_comm (s * s) (c * c)
    omega
  have h2 : (2 * c * s) * (2 * c * s) = 4 * (c * c * (s * s)) := by
    calc (2 * c * s) * (2 * c * s)
        = (2 * (c * s)) * (2 * (c * s)) := by rw [Int.mul_assoc 2 c s]
      _ = 2 * (c * s * (2 * (c * s))) := by rw [Int.mul_assoc]
      _ = 2 * (2 * (c * s * (c * s))) := by
            rw [Int.mul_left_comm (c * s) 2 (c * s)]
      _ = 4 * (c * s * (c * s)) := by rw [← Int.mul_assoc]; rfl
      _ = 4 * (c * (s * (c * s))) := by rw [Int.mul_assoc]
      _ = 4 * (c * (c * (s * s))) := by rw [Int.mul_left_comm s c s]
      _ = 4 * (c * c * (s * s)) := by rw [← Int.mul_assoc c c (s * s)]
  have h3 : (c * c + s * s) * (c * c + s * s) =
      c * c * (c * c) + 2 * (c * c * (s * s)) + s * s * (s * s) := by
    have a1 := Int.add_mul (c * c) (s * s) (c * c + s * s)
    have a2 := Int.mul_add (c * c) (c * c) (s * s)
    have a3 := Int.mul_add (s * s) (c * c) (s * s)
    have a4 : s * s * (c * c) = c * c * (s * s) := Int.mul_comm (s * s) (c * c)
    omega
  omega

/-- Exact 2D Lagrange identity: `(p X + q Y)^2 + (p Y - q X)^2 = (p^2 + q^2)(X^2 + Y^2)`. -/
theorem lagrange_identity_2d (p q x y : Int) :
    (p * x + q * y) * (p * x + q * y) + (p * y - q * x) * (p * y - q * x) =
      (p * p + q * q) * (x * x + y * y) := by
  have c1 : p * x * (q * y) = p * q * (x * y) := by
    calc p * x * (q * y) = p * (x * (q * y)) := Int.mul_assoc _ _ _
      _ = p * (q * (x * y)) := by rw [Int.mul_left_comm x q y]
      _ = p * q * (x * y) := (Int.mul_assoc _ _ _).symm
  have c2 : p * y * (q * x) = p * q * (x * y) := by
    calc p * y * (q * x) = p * (y * (q * x)) := Int.mul_assoc _ _ _
      _ = p * (q * (y * x)) := by rw [Int.mul_left_comm y q x]
      _ = p * (q * (x * y)) := by rw [Int.mul_comm y x]
      _ = p * q * (x * y) := (Int.mul_assoc _ _ _).symm
  have c3 : p * x * (p * x) = p * p * (x * x) := by
    calc p * x * (p * x) = p * (x * (p * x)) := Int.mul_assoc _ _ _
      _ = p * (p * (x * x)) := by rw [Int.mul_left_comm x p x]
      _ = p * p * (x * x) := (Int.mul_assoc _ _ _).symm
  have c4 : q * y * (q * y) = q * q * (y * y) := by
    calc q * y * (q * y) = q * (y * (q * y)) := Int.mul_assoc _ _ _
      _ = q * (q * (y * y)) := by rw [Int.mul_left_comm y q y]
      _ = q * q * (y * y) := (Int.mul_assoc _ _ _).symm
  have c5 : p * y * (p * y) = p * p * (y * y) := by
    calc p * y * (p * y) = p * (y * (p * y)) := Int.mul_assoc _ _ _
      _ = p * (p * (y * y)) := by rw [Int.mul_left_comm y p y]
      _ = p * p * (y * y) := (Int.mul_assoc _ _ _).symm
  have c6 : q * x * (q * x) = q * q * (x * x) := by
    calc q * x * (q * x) = q * (x * (q * x)) := Int.mul_assoc _ _ _
      _ = q * (q * (x * x)) := by rw [Int.mul_left_comm x q x]
      _ = q * q * (x * x) := (Int.mul_assoc _ _ _).symm
  have e1 : (p * x + q * y) * (p * x + q * y) =
      p * x * (p * x) + 2 * (p * x * (q * y)) + q * y * (q * y) := by
    have a1 := Int.add_mul (p * x) (q * y) (p * x + q * y)
    have a2 := Int.mul_add (p * x) (p * x) (q * y)
    have a3 := Int.mul_add (q * y) (p * x) (q * y)
    have a4 := Int.mul_comm (q * y) (p * x)
    omega
  have e2 : (p * y - q * x) * (p * y - q * x) =
      p * y * (p * y) - 2 * (p * y * (q * x)) + q * x * (q * x) := by
    have a1 := Int.sub_mul (p * y) (q * x) (p * y - q * x)
    have a2 := Int.mul_sub (p * y) (p * y) (q * x)
    have a3 := Int.mul_sub (q * x) (p * y) (q * x)
    have a4 := Int.mul_comm (q * x) (p * y)
    omega
  have e3 : (p * p + q * q) * (x * x + y * y) =
      p * p * (x * x) + p * p * (y * y) + q * q * (x * x) + q * q * (y * y) := by
    have a1 := Int.add_mul (p * p) (q * q) (x * x + y * y)
    have a2 := Int.mul_add (p * p) (x * x) (y * y)
    have a3 := Int.mul_add (q * q) (x * x) (y * y)
    omega
  omega

/-- Every integer square is nonnegative. -/
theorem int_sq_nonneg (a : Int) : 0 ≤ a * a := by
  cases Int.le_total 0 a with
  | inl h => exact Int.mul_nonneg h h
  | inr h =>
    have hn : 0 ≤ -a := by omega
    have hsq : (-a) * (-a) = a * a := Int.neg_mul_neg a a
    rw [← hsq]
    exact Int.mul_nonneg hn hn

/-- Monotonicity of squaring for nonnegative integers (`b >= 0`, `a^2 <= b^2` -> `a <= b`). -/
theorem le_of_sq_le_sq {a b : Int} (hb : 0 ≤ b) (hsq : a * a ≤ b * b) : a ≤ b := by
  cases Int.le_total a b with
  | inl h => exact h
  | inr h =>
    have ha : 0 ≤ a := by omega
    have hba : 0 ≤ a - b := by omega
    have hab : 0 ≤ a + b := by omega
    have hdiff : a * a - b * b = (a - b) * (a + b) := by
      have e1 := Int.sub_mul a b (a + b)
      have e2 := Int.mul_add a a b
      have e3 := Int.mul_add b a b
      have e4 := Int.mul_comm b a
      omega
    have hge : 0 ≤ (a - b) * (a + b) := Int.mul_nonneg hba hab
    have hzero : (a - b) * (a + b) = 0 := by omega
    by_cases h1 : a - b = 0
    · omega
    · by_cases h2 : a + b = 0
      · omega
      · have hgt1 : 0 < a - b := by omega
        have hgt2 : 0 < a + b := by omega
        have hpos : 0 < (a - b) * (a + b) := Int.mul_pos hgt1 hgt2
        omega

/-- 2D Cauchy-Schwarz inequality: `(p X + q Y)^2 <= (p^2 + q^2)(X^2 + Y^2)`. -/
theorem cauchy_schwarz_2d_sq (p q x y : Int) :
    (p * x + q * y) * (p * x + q * y) ≤ (p * p + q * q) * (x * x + y * y) := by
  have hlag := lagrange_identity_2d p q x y
  have hsq := int_sq_nonneg (p * y - q * x)
  omega

/-- Exact phase-projection lower bound certificate:
    if `p^2 + q^2 <= a^2`, `X^2 + Y^2 <= R^2`, `0 <= a`, `0 <= R`, then `p X + q Y <= a R`. -/
theorem phase_projection_bound {p q x y a r : Int}
    (ha : 0 ≤ a) (hr : 0 ≤ r)
    (hpq : p * p + q * q ≤ a * a) (hxy : x * x + y * y ≤ r * r) :
    p * x + q * y ≤ a * r := by
  have hcs := cauchy_schwarz_2d_sq p q x y
  have hnonneg_pq : 0 ≤ p * p + q * q := by
    have h1 := int_sq_nonneg p; have h2 := int_sq_nonneg q; omega
  have hnonneg_xy : 0 ≤ x * x + y * y := by
    have h1 := int_sq_nonneg x; have h2 := int_sq_nonneg y; omega
  have hm1 : (p * p + q * q) * (x * x + y * y) ≤ (a * a) * (x * x + y * y) :=
    Int.mul_le_mul_of_nonneg_right hpq hnonneg_xy
  have hm2 : (a * a) * (x * x + y * y) ≤ (a * a) * (r * r) :=
    Int.mul_le_mul_of_nonneg_left hxy (int_sq_nonneg a)
  have har_sq : (a * a) * (r * r) = (a * r) * (a * r) := by
    calc (a * a) * (r * r) = a * (a * (r * r)) := Int.mul_assoc _ _ _
      _ = a * (r * (a * r)) := by rw [Int.mul_left_comm a r r]
      _ = (a * r) * (a * r) := (Int.mul_assoc _ _ _).symm
  have hsq : (p * x + q * y) * (p * x + q * y) ≤ (a * r) * (a * r) := by omega
  exact le_of_sq_le_sq (Int.mul_nonneg ha hr) hsq

/-- Binary Minkowski triangle inequality in squared form:
    if `x1^2 + y1^2 <= r1^2`, `x2^2 + y2^2 <= r2^2`, `0 <= r1`, `0 <= r2`,
    then `(x1+x2)^2 + (y1+y2)^2 <= (r1+r2)^2`. -/
theorem minkowski_2d_pair {x1 y1 r1 x2 y2 r2 : Int}
    (hr1 : 0 ≤ r1) (hr2 : 0 ≤ r2)
    (h1 : x1 * x1 + y1 * y1 ≤ r1 * r1) (h2 : x2 * x2 + y2 * y2 ≤ r2 * r2) :
    (x1 + x2) * (x1 + x2) + (y1 + y2) * (y1 + y2) ≤ (r1 + r2) * (r1 + r2) := by
  have hdot : x1 * x2 + y1 * y2 ≤ r1 * r2 := phase_projection_bound hr1 hr2 h1 h2
  have ex : (x1 + x2) * (x1 + x2) = x1 * x1 + 2 * (x1 * x2) + x2 * x2 := by
    have a1 := Int.add_mul x1 x2 (x1 + x2)
    have a2 := Int.mul_add x1 x1 x2
    have a3 := Int.mul_add x2 x1 x2
    have a4 := Int.mul_comm x2 x1
    omega
  have ey : (y1 + y2) * (y1 + y2) = y1 * y1 + 2 * (y1 * y2) + y2 * y2 := by
    have a1 := Int.add_mul y1 y2 (y1 + y2)
    have a2 := Int.mul_add y1 y1 y2
    have a3 := Int.mul_add y2 y1 y2
    have a4 := Int.mul_comm y2 y1
    omega
  have er : (r1 + r2) * (r1 + r2) = r1 * r1 + 2 * (r1 * r2) + r2 * r2 := by
    have a1 := Int.add_mul r1 r2 (r1 + r2)
    have a2 := Int.mul_add r1 r1 r2
    have a3 := Int.mul_add r2 r1 r2
    have a4 := Int.mul_comm r2 r1
    omega
  omega

/-- Sum of radii over a list of `(x, y, r)` triples. -/
def sumR : List (Int × Int × Int) → Int
  | [] => 0
  | (_, _, r) :: xs => r + sumR xs

def sumX3 : List (Int × Int × Int) → Int
  | [] => 0
  | (x, _, _) :: xs => x + sumX3 xs

def sumY3 : List (Int × Int × Int) → Int
  | [] => 0
  | (_, y, _) :: xs => y + sumY3 xs

/-- Predicate that every `(x, y, r)` in the list satisfies `0 <= r` and `x^2 + y^2 <= r^2`. -/
def AllNormBounded : List (Int × Int × Int) → Prop
  | [] => True
  | (x, y, r) :: xs => 0 ≤ r ∧ x * x + y * y ≤ r * r ∧ AllNormBounded xs

theorem sumR_nonneg : ∀ (xs : List (Int × Int × Int)), AllNormBounded xs → 0 ≤ sumR xs
  | [], _ => Int.le_refl 0
  | (_, _, r) :: xs, ⟨hr, _, hrest⟩ => by
    have ih := sumR_nonneg xs hrest
    simp [sumR]
    omega

/-- Discrete integral Minkowski / Jensen triangle inequality for arbitrary finite weighted sums:
    if `x_i^2 + y_i^2 <= r_i^2` with `r_i >= 0` for all `i`, then
    `(∑ x_i)^2 + (∑ y_i)^2 <= (∑ r_i)^2`. -/
theorem minkowski_2d_list (xs : List (Int × Int × Int)) (h : AllNormBounded xs) :
    sumX3 xs * sumX3 xs + sumY3 xs * sumY3 xs ≤ sumR xs * sumR xs := by
  induction xs with
  | nil => exact Int.le_refl 0
  | cons p xs ih =>
    rcases p with ⟨x, y, r⟩
    rcases h with ⟨hr, hxy, hrest⟩
    have hprev := ih hrest
    have hr_rest := sumR_nonneg xs hrest
    simp only [sumX3, sumY3, sumR]
    exact minkowski_2d_pair hr hr_rest hxy hprev

/-- Exact SOS identity for the `h = 3` Young tangent upper bound:
    `2 z^3 + ρ^3 - 3 ρ z^2 = (z - ρ)^2 (2 z + ρ)`. -/
theorem young_h3_sos_identity (z rho : Int) :
    2 * (z * z * z) + rho * rho * rho - 3 * rho * (z * z) =
      (z - rho) * (z - rho) * (2 * z + rho) := by
  have hsq : (z - rho) * (z - rho) = z * z - 2 * (rho * z) + rho * rho := by
    have a1 := Int.sub_mul z rho (z - rho)
    have a2 := Int.mul_sub z z rho
    have a3 := Int.mul_sub rho z rho
    have a4 := Int.mul_comm z rho
    omega
  have h1 : (z * z - 2 * (rho * z) + rho * rho) * (2 * z + rho) =
      (z * z) * (2 * z + rho) - (2 * (rho * z)) * (2 * z + rho) + (rho * rho) * (2 * z + rho) := by
    have b1 := Int.add_mul (z * z - 2 * (rho * z)) (rho * rho) (2 * z + rho)
    have b2 := Int.sub_mul (z * z) (2 * (rho * z)) (2 * z + rho)
    omega
  have t1 : (z * z) * (2 * z + rho) = 2 * (z * z * z) + rho * (z * z) := by
    rw [Int.mul_add]
    have u1 : z * z * (2 * z) = 2 * (z * z * z) := by rw [Int.mul_left_comm (z * z) 2 z]
    have u2 : z * z * rho = rho * (z * z) := Int.mul_comm _ _
    omega
  have t2 : (2 * (rho * z)) * (2 * z + rho) = 4 * (rho * (z * z)) + 2 * (rho * rho * z) := by
    rw [Int.mul_add]
    have u1 : 2 * (rho * z) * (2 * z) = 4 * (rho * (z * z)) := by
      calc 2 * (rho * z) * (2 * z) = 2 * (rho * z * (2 * z)) := Int.mul_assoc _ _ _
        _ = 2 * (2 * (rho * z * z)) := by rw [Int.mul_left_comm (rho * z) 2 z]
        _ = 4 * (rho * z * z) := by rw [← Int.mul_assoc]; rfl
        _ = 4 * (rho * (z * z)) := by rw [Int.mul_assoc rho z z]
    have u2 : 2 * (rho * z) * rho = 2 * (rho * rho * z) := by
      calc 2 * (rho * z) * rho = 2 * (rho * z * rho) := Int.mul_assoc _ _ _
        _ = 2 * (rho * (z * rho)) := by rw [Int.mul_assoc rho z rho]
        _ = 2 * (rho * (rho * z)) := by rw [Int.mul_comm z rho]
        _ = 2 * (rho * rho * z) := by rw [← Int.mul_assoc rho rho z]
    omega
  have t3 : (rho * rho) * (2 * z + rho) = 2 * (rho * rho * z) + rho * rho * rho := by
    rw [Int.mul_add]
    have u1 : rho * rho * (2 * z) = 2 * (rho * rho * z) := by rw [Int.mul_left_comm (rho * rho) 2 z]
    omega
  have ha : 3 * rho * (z * z) = 3 * (rho * (z * z)) := Int.mul_assoc 3 rho (z * z)
  rw [hsq, h1, t1, t2, t3]
  omega

/-- Exact `h = 3` Young tangent inequality: for `z >= 0` and `ρ >= 0`, `3 ρ z^2 <= 2 z^3 + ρ^3`. -/
theorem young_h3_bound {z rho : Int} (hz : 0 ≤ z) (hrho : 0 ≤ rho) :
    3 * rho * (z * z) ≤ 2 * (z * z * z) + rho * rho * rho := by
  have hid := young_h3_sos_identity z rho
  have h1 : 0 ≤ (z - rho) * (z - rho) := int_sq_nonneg (z - rho)
  have h2 : 0 ≤ 2 * z + rho := by omega
  have h3 : 0 ≤ (z - rho) * (z - rho) * (2 * z + rho) := Int.mul_nonneg h1 h2
  omega

/-- Exact `h = 4` Young tangent inequality: for all `z, ρ`, `2 ρ z^2 <= z^4 + ρ^2`. -/
theorem young_h4_bound (z rho : Int) :
    2 * rho * (z * z) ≤ (z * z) * (z * z) + rho * rho := by
  have hsq : 0 ≤ (z * z - rho) * (z * z - rho) := int_sq_nonneg (z * z - rho)
  have e : (z * z - rho) * (z * z - rho) =
      (z * z) * (z * z) - 2 * (rho * (z * z)) + rho * rho := by
    have a1 := Int.sub_mul (z * z) rho (z * z - rho)
    have a2 := Int.mul_sub (z * z) (z * z) rho
    have a3 := Int.mul_sub rho (z * z) rho
    have a4 := Int.mul_comm (z * z) rho
    omega
  have assoc : 2 * rho * (z * z) = 2 * (rho * (z * z)) := Int.mul_assoc 2 rho (z * z)
  omega

/-- Exact `h = 3` concave-chord lower bound: if `0 <= z <= μ`, then `z^3 <= μ z^2`. -/
theorem concave_chord_h3 {z mu : Int} (hle : z ≤ mu) :
    z * z * z ≤ mu * (z * z) := by
  have h1 : 0 ≤ z * z := int_sq_nonneg z
  have h2 : z * (z * z) ≤ mu * (z * z) := Int.mul_le_mul_of_nonneg_right hle h1
  have h3 : z * z * z = z * (z * z) := Int.mul_assoc z z z
  omega

/-- Exact `h = 4` concave-chord lower bound: if `0 <= z <= μ`, then `z^4 <= μ^2 z^2`. -/
theorem concave_chord_h4 {z mu : Int} (hz : 0 ≤ z) (hle : z ≤ mu) :
    (z * z) * (z * z) ≤ (mu * mu) * (z * z) := by
  have hmu : 0 ≤ mu := by omega
  have hsq_le : z * z ≤ mu * mu := by
    have a1 : z * z ≤ mu * z := Int.mul_le_mul_of_nonneg_right hle hz
    have a2 : mu * z ≤ mu * mu := Int.mul_le_mul_of_nonneg_left hle hmu
    omega
  exact Int.mul_le_mul_of_nonneg_right hsq_le (int_sq_nonneg z)

end Erdos791FourierBochner
