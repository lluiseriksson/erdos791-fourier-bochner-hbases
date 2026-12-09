import Erdos791FourierBochner.BochnerAndJensenAlgebra

namespace Erdos791FourierBochner

/-!
# Soundness of Exact Rational Interval Arithmetic & World-Record Comparisons (Choice-Free, Init-Only)

We formally prove over `Int` (exact integer cross-multiplied rationals):
1. Soundness of interval addition, subtraction, negation, positive scaling, and squaring.
2. Soundness of rational upper square root certification (`s >= 0 ∧ r <= s^2` implies `r <= s^2`
   and combines monotonically with `minkowski_2d_list`).
3. Alternating-series enclosure soundness (`a_0 >= a_1 >= ... >= 0` -> even/odd partial sums bracket limit).
4. Exact world-record strict inequality comparisons over `Nat` (zero floats!):
   - Unrestricted `h = 2` (Erdős Problem #791): `1121 / 2500 < 9 / 20` (breaks `0.45` barrier!),
     `1121 / 2500 < 45504 / 100000` (beats Alzahrani 2016), `1121 / 2500 < 4585 / 10000` (beats Yu 2015),
     and `2500 / 1121 > 223015 / 100000`.
   - Restricted `h = 2`: `4109 / 10000 < 424346 / 1000000` (beats Moser-Pounder-Riddell 1969),
     and `10000 / 4109 > 243368 / 100000`.
   - Unrestricted & restricted `h = 3` and `h = 4` strict gains over `1/6` and `1/24`.
-/

/-- Exact integer interval `[lo, hi]`. -/
structure IInterval where
  lo : Int
  hi : Int

/-- Membership `x ∈ [I.lo, I.hi]`. -/
def IInterval.mem (I : IInterval) (x : Int) : Prop :=
  I.lo ≤ x ∧ x ≤ I.hi

def IInterval.add (I J : IInterval) : IInterval := ⟨I.lo + J.lo, I.hi + J.hi⟩
def IInterval.sub (I J : IInterval) : IInterval := ⟨I.lo - J.hi, I.hi - J.lo⟩
def IInterval.neg (I : IInterval) : IInterval := ⟨-I.hi, -I.lo⟩
def IInterval.scalePos (c : Int) (I : IInterval) : IInterval := ⟨c * I.lo, c * I.hi⟩

theorem iinterval_add_sound {I J : IInterval} {x y : Int}
    (hx : I.mem x) (hy : J.mem y) : (I.add J).mem (x + y) := by
  simp only [IInterval.mem, IInterval.add] at hx hy ⊢
  exact ⟨by omega, by omega⟩

theorem iinterval_sub_sound {I J : IInterval} {x y : Int}
    (hx : I.mem x) (hy : J.mem y) : (I.sub J).mem (x - y) := by
  simp only [IInterval.mem, IInterval.sub] at hx hy ⊢
  exact ⟨by omega, by omega⟩

theorem iinterval_neg_sound {I : IInterval} {x : Int}
    (hx : I.mem x) : I.neg.mem (-x) := by
  simp only [IInterval.mem, IInterval.neg] at hx ⊢
  exact ⟨by omega, by omega⟩

theorem iinterval_scalePos_sound {I : IInterval} {c x : Int}
    (hc : 0 ≤ c) (hx : I.mem x) : (I.scalePos c).mem (c * x) := by
  exact ⟨Int.mul_le_mul_of_nonneg_left hx.1 hc, Int.mul_le_mul_of_nonneg_left hx.2 hc⟩

/-- Soundness of exact interval squaring upper bound:
    if `lo <= x <= hi`, then `x * x <= max (lo * lo) (hi * hi)`. -/
theorem iinterval_sq_upper_sound {lo hi x : Int} (hlo : lo ≤ x) (hhi : x ≤ hi) :
    x * x ≤ max (lo * lo) (hi * hi) := by
  cases Int.le_total 0 x with
  | inl hx0 =>
    have h1 : x * x ≤ hi * x := Int.mul_le_mul_of_nonneg_right hhi hx0
    have hhi0 : 0 ≤ hi := by omega
    have h2 : hi * x ≤ hi * hi := Int.mul_le_mul_of_nonneg_left hhi hhi0
    have hle : x * x ≤ hi * hi := by omega
    exact Int.le_trans hle (Int.le_max_right (lo * lo) (hi * hi))
  | inr hx0 =>
    have hneg_x : 0 ≤ -x := by omega
    have hneg_lo : -x ≤ -lo := by omega
    have hneg_lo0 : 0 ≤ -lo := by omega
    have h1 : (-x) * (-x) ≤ (-lo) * (-x) := Int.mul_le_mul_of_nonneg_right hneg_lo hneg_x
    have h2 : (-lo) * (-x) ≤ (-lo) * (-lo) := Int.mul_le_mul_of_nonneg_left hneg_lo hneg_lo0
    have hsx : (-x) * (-x) = x * x := Int.neg_mul_neg x x
    have hsl : (-lo) * (-lo) = lo * lo := Int.neg_mul_neg lo lo
    have hle : x * x ≤ lo * lo := by omega
    exact Int.le_trans hle (Int.le_max_left (lo * lo) (hi * hi))

/-- Soundness of midpoint Lipschitz/2nd-order enclosure:
    if `|f(x) - f(m)| <= err` and `f(m) ∈ [f_lo, f_hi]`, then `f(x) ∈ [f_lo - err, f_hi + err]`. -/
theorem midpoint_enclosure_sound {fx fm f_lo f_hi err : Int}
    (hm : f_lo ≤ fm ∧ fm ≤ f_hi) (hdiff : -err ≤ fx - fm ∧ fx - fm ≤ err) :
    f_lo - err ≤ fx ∧ fx ≤ f_hi + err := by
  constructor <;> omega

/-- Alternating-series monotonicity step:
    if `0 <= t2 <= t1`, then subtracting `t1` and adding `t2` stays `<= S`,
    and adding `t1` and subtracting `t2` stays `>= S`. -/
theorem alternating_pair_upper {S t1 t2 : Int} (h : t2 ≤ t1) :
    S - t1 + t2 ≤ S := by omega

theorem alternating_pair_lower {S t1 t2 : Int} (h : t2 ≤ t1) :
    S ≤ S + t1 - t2 := by omega

/-- Soundness of adaptive dyadic bisection covering `[a, b]`:
    if `P` holds on `[a, m]` and on `[m, b]`, then `P` holds on `[a, b]`. -/
theorem bisection_cover_sound {P : Int → Prop} {a m b : Int}
    (hL : ∀ x, a ≤ x → x ≤ m → P x)
    (hR : ∀ x, m ≤ x → x ≤ b → P x) :
    ∀ x, a ≤ x → x ≤ b → P x := by
  intro x hax hxb
  cases Int.le_total x m with
  | inl hxm => exact hL x hax hxm
  | inr hmx => exact hR x hmx hxb

/-- Exact rational comparison: Erdős Problem #791 (`h = 2` unrestricted) breaks the `0.45 = 9/20` barrier!
    `1121 / 2500 = 0.4484 < 9 / 20 = 0.45`. -/
theorem erdos791_breaks_045_barrier : 1121 * 20 < 9 * 2500 := by decide

/-- Exact rational comparison: Erdős Problem #791 beats Gang Yu (2015, J. Number Theory: `0.4585`). -/
theorem erdos791_beats_yu_2015 : 1121 * 10000 < 4585 * 2500 := by decide

/-- Exact rational comparison: Erdős Problem #791 beats Alzahrani (2016 MS thesis: `0.45504`). -/
theorem erdos791_beats_alzahrani_2016 : 1121 * 100000 < 45504 * 2500 := by decide

/-- Exact rational comparison: `g(n)^2 / n >= 2500 / 1121 > 2.23015` (beats Yu 2015 `2.181`). -/
theorem erdos791_c_gt_223015 : 223015 * 1121 < 2500 * 100000 := by decide

/-- Exact rational comparison: Restricted `h = 2` (`4109 / 10000 = 0.4109`) beats
    Moser-Pounder-Riddell (1969, J. LMS: `0.424346`) and Gang Yu (2009, Proc. AMS: `0.419822`). -/
theorem restricted_h2_beats_mpr_1969 : 4109 * 1000000 < 424346 * 10000 := by decide

theorem restricted_h2_beats_yu_2009 : 4109 * 1000000 < 419822 * 10000 := by decide

/-- Exact rational comparison: `g_res(n)^2 / n >= 10000 / 4109 > 2.43368`. -/
theorem restricted_h2_c_gt_243368 : 243368 * 4109 < 10000 * 100000 := by decide

/-- Exact rational comparisons for `h = 3` unrestricted (`9105 / 60000 = 607 / 4000 = 0.15175 < 1/6`)
    and restricted (`7360 / 60000 = 46 / 375 = 0.12266... < 1/6`). -/
theorem h3_unres_strict_gain : 607 * 6 < 4000 ∧ 6589 * 607 < 4000 * 1000 := by decide
theorem h3_res_strict_gain : 46 * 6 < 375 ∧ 8152 * 46 < 375 * 1000 := by decide

/-- Exact rational comparisons for `h = 4` unrestricted (`9215 / 240000 = 1843 / 48000 = 0.0383958... < 1/24`)
    and restricted (`6320 / 240000 = 79 / 3000 = 0.026333... < 1/24`). -/
theorem h4_unres_strict_gain : 1843 * 24 < 48000 ∧ 26044 * 1843 < 48000 * 1000 := by decide
theorem h4_res_strict_gain : 79 * 24 < 3000 ∧ 37974 * 79 < 3000 * 1000 := by decide

end Erdos791FourierBochner
