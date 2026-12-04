import Goldbach.LocalSieve
import Mathlib.Data.Int.DivMod
import Mathlib.Data.Real.Sqrt

/-! Sound integer rounding primitives for the revised verifier.
The scale is arbitrary and positive; no floating-point evaluation is used.
This module certifies mathematical operations, not execution of the Python VM.
-/
namespace Goldbach
namespace FixedPoint

def ceilDiv (a b : ℤ) : ℤ := -((-a) / b)

theorem floorDiv_mul_le (a : ℤ) {b : ℤ} (hb : 0 < b) : (a / b) * b ≤ a :=
  Int.ediv_mul_le a (ne_of_gt hb)

theorem le_ceilDiv_mul (a : ℤ) {b : ℤ} (hb : 0 < b) : a ≤ ceilDiv a b * b := by
  have h := floorDiv_mul_le (-a) hb
  unfold ceilDiv
  nlinarith

theorem floorDiv_le (a : ℤ) {b : ℤ} (hb : 0 < b) :
    ((a / b : ℤ) : ℝ) ≤ (a : ℝ) / (b : ℝ) := by
  apply (le_div_iff₀ (by exact_mod_cast hb)).2
  exact_mod_cast floorDiv_mul_le a hb

theorem le_ceilDiv (a : ℤ) {b : ℤ} (hb : 0 < b) :
    (a : ℝ) / (b : ℝ) ≤ (ceilDiv a b : ℝ) := by
  apply (div_le_iff₀ (by exact_mod_cast hb)).2
  exact_mod_cast le_ceilDiv_mul a hb

structure Interval where
  lo : ℤ
  hi : ℤ
  deriving DecidableEq

/-- Equivalent to lo/scale <= x <= hi/scale when the scale is positive. -/
def Contains (s : ℤ) (I : Interval) (x : ℝ) : Prop :=
  (I.lo : ℝ) ≤ (s : ℝ) * x ∧ (s : ℝ) * x ≤ (I.hi : ℝ)

def exact (s a : ℤ) : Interval := ⟨s*a, s*a⟩
def rational (s a b : ℤ) : Interval := ⟨(s*a)/b, ceilDiv (s*a) b⟩
def add (I J : Interval) : Interval := ⟨I.lo+J.lo, I.hi+J.hi⟩
def neg (I : Interval) : Interval := ⟨-I.hi, -I.lo⟩
def sub (I J : Interval) : Interval := ⟨I.lo-J.hi, I.hi-J.lo⟩
def minimum (I J : Interval) : Interval := ⟨min I.lo J.lo, min I.hi J.hi⟩
def maximum (I J : Interval) : Interval := ⟨max I.lo J.lo, max I.hi J.hi⟩

theorem exact_sound (s a : ℤ) : Contains s (exact s a) (a : ℝ) := by
  simp [Contains, exact]

theorem rational_sound (s a : ℤ) {b : ℤ} (hb : 0 < b) :
    Contains s (rational s a b) ((a : ℝ) / (b : ℝ)) := by
  have h := And.intro (floorDiv_le (s*a) hb) (le_ceilDiv (s*a) hb)
  simpa only [Contains, rational, Int.cast_mul, mul_div_assoc] using h

theorem add_sound {s : ℤ} {I J : Interval} {x y : ℝ}
    (hx : Contains s I x) (hy : Contains s J y) : Contains s (add I J) (x+y) := by
  dsimp [Contains, add] at *
  push_cast
  constructor <;> nlinarith [hx.1, hx.2, hy.1, hy.2]

theorem neg_sound {s : ℤ} {I : Interval} {x : ℝ}
    (hx : Contains s I x) : Contains s (neg I) (-x) := by
  dsimp [Contains, neg] at *
  push_cast
  constructor <;> nlinarith [hx.1, hx.2]

theorem sub_sound {s : ℤ} {I J : Interval} {x y : ℝ}
    (hx : Contains s I x) (hy : Contains s J y) : Contains s (sub I J) (x-y) := by
  dsimp [Contains, sub] at *
  push_cast
  constructor <;> nlinarith [hx.1, hx.2, hy.1, hy.2]

theorem minimum_sound {s : ℤ} (hs : 0 < s) {I J : Interval} {x y : ℝ}
    (hx : Contains s I x) (hy : Contains s J y) : Contains s (minimum I J) (min x y) := by
  have hsR : (0 : ℝ) ≤ s := by exact_mod_cast hs.le
  dsimp [Contains, minimum] at *
  push_cast
  rw [mul_min_of_nonneg _ _ hsR]
  exact ⟨min_le_min hx.1 hy.1, min_le_min hx.2 hy.2⟩

theorem maximum_sound {s : ℤ} (hs : 0 < s) {I J : Interval} {x y : ℝ}
    (hx : Contains s I x) (hy : Contains s J y) : Contains s (maximum I J) (max x y) := by
  have hsR : (0 : ℝ) ≤ s := by exact_mod_cast hs.le
  dsimp [Contains, maximum] at *
  push_cast
  rw [mul_max_of_nonneg _ _ hsR]
  exact ⟨max_le_max hx.1 hy.1, max_le_max hx.2 hy.2⟩

/-- Bilinear extrema on a rectangle occur among its four corners. -/
theorem rectangle_product_bounds {a b c d l u x y : ℝ}
    (hx : a ≤ x ∧ x ≤ b) (hy : c ≤ y ∧ y ≤ d)
    (hl : l ≤ a*c ∧ l ≤ a*d ∧ l ≤ b*c ∧ l ≤ b*d)
    (hu : a*c ≤ u ∧ a*d ≤ u ∧ b*c ≤ u ∧ b*d ≤ u) :
    l ≤ x*y ∧ x*y ≤ u := by
  have hc : l ≤ x*c ∧ x*c ≤ u := by
    by_cases hc0 : 0 ≤ c
    · exact ⟨hl.1.trans (mul_le_mul_of_nonneg_right hx.1 hc0),
        (mul_le_mul_of_nonneg_right hx.2 hc0).trans hu.2.2.1⟩
    · have hc0' : c ≤ 0 := le_of_not_ge hc0
      exact ⟨hl.2.2.1.trans (mul_le_mul_of_nonpos_right hx.2 hc0'),
        (mul_le_mul_of_nonpos_right hx.1 hc0').trans hu.1⟩
  have hd : l ≤ x*d ∧ x*d ≤ u := by
    by_cases hd0 : 0 ≤ d
    · exact ⟨hl.2.1.trans (mul_le_mul_of_nonneg_right hx.1 hd0),
        (mul_le_mul_of_nonneg_right hx.2 hd0).trans hu.2.2.2⟩
    · have hd0' : d ≤ 0 := le_of_not_ge hd0
      exact ⟨hl.2.2.2.trans (mul_le_mul_of_nonpos_right hx.2 hd0'),
        (mul_le_mul_of_nonpos_right hx.1 hd0').trans hu.2.1⟩
  by_cases hx0 : 0 ≤ x
  · exact ⟨hc.1.trans (mul_le_mul_of_nonneg_left hy.1 hx0),
      (mul_le_mul_of_nonneg_left hy.2 hx0).trans hd.2⟩
  · have hx0' : x ≤ 0 := le_of_not_ge hx0
    exact ⟨hd.1.trans (mul_le_mul_of_nonpos_left hy.2 hx0'),
      (mul_le_mul_of_nonpos_left hy.1 hx0').trans hc.2⟩

def mulLower (I J : Interval) : ℤ :=
  min (min (I.lo*J.lo) (I.lo*J.hi)) (min (I.hi*J.lo) (I.hi*J.hi))
def mulUpper (I J : Interval) : ℤ :=
  max (max (I.lo*J.lo) (I.lo*J.hi)) (max (I.hi*J.lo) (I.hi*J.hi))
def mul (s : ℤ) (I J : Interval) : Interval :=
  ⟨mulLower I J / s, ceilDiv (mulUpper I J) s⟩

theorem mul_sound {s : ℤ} (hs : 0 < s) {I J : Interval} {x y : ℝ}
    (hx : Contains s I x) (hy : Contains s J y) : Contains s (mul s I J) (x*y) := by
  have hsR : (0 : ℝ) < s := by exact_mod_cast hs
  have hl : (mulLower I J : ℝ) ≤ (I.lo : ℝ)*(J.lo : ℝ) ∧
      (mulLower I J : ℝ) ≤ (I.lo : ℝ)*(J.hi : ℝ) ∧
      (mulLower I J : ℝ) ≤ (I.hi : ℝ)*(J.lo : ℝ) ∧
      (mulLower I J : ℝ) ≤ (I.hi : ℝ)*(J.hi : ℝ) := by
    dsimp [mulLower]
    push_cast
    exact ⟨(min_le_left _ _).trans (min_le_left _ _),
      (min_le_left _ _).trans (min_le_right _ _),
      (min_le_right _ _).trans (min_le_left _ _),
      (min_le_right _ _).trans (min_le_right _ _)⟩
  have hu : (I.lo : ℝ)*(J.lo : ℝ) ≤ (mulUpper I J : ℝ) ∧
      (I.lo : ℝ)*(J.hi : ℝ) ≤ (mulUpper I J : ℝ) ∧
      (I.hi : ℝ)*(J.lo : ℝ) ≤ (mulUpper I J : ℝ) ∧
      (I.hi : ℝ)*(J.hi : ℝ) ≤ (mulUpper I J : ℝ) := by
    dsimp [mulUpper]
    push_cast
    exact ⟨(le_max_left _ _).trans (le_max_left _ _),
      (le_max_right _ _).trans (le_max_left _ _),
      (le_max_left _ _).trans (le_max_right _ _),
      (le_max_right _ _).trans (le_max_right _ _)⟩
  have h := rectangle_product_bounds hx hy hl hu
  constructor
  · change ((mulLower I J / s : ℤ) : ℝ) ≤ (s : ℝ)*(x*y)
    apply (floorDiv_le _ hs).trans
    apply (div_le_iff₀ hsR).2
    nlinarith [h.1]
  · change (s : ℝ)*(x*y) ≤ (ceilDiv (mulUpper I J) s : ℝ)
    apply le_trans _ (le_ceilDiv _ hs)
    apply (le_div_iff₀ hsR).2
    nlinarith [h.2]

/-- Positive-denominator reciprocal, allowing a negative numerator via mul_sound. -/
def invPos (s : ℤ) (I : Interval) : Interval :=
  ⟨s*s / I.hi, ceilDiv (s*s) I.lo⟩

theorem invPos_sound {s : ℤ} (hs : 0 < s) {I : Interval} {x : ℝ}
    (hlo : 0 < I.lo) (hx : Contains s I x) : Contains s (invPos s I) (1/x) := by
  have hsR : (0 : ℝ) < s := by exact_mod_cast hs
  have hloR : (0 : ℝ) < I.lo := by exact_mod_cast hlo
  have hx0 : 0 < x := by nlinarith [hx.1]
  have hhiR : (0 : ℝ) < I.hi := lt_of_lt_of_le (mul_pos hsR hx0) hx.2
  have hhi : 0 < I.hi := by exact_mod_cast hhiR
  constructor
  · change (((s*s)/I.hi : ℤ) : ℝ) ≤ (s : ℝ)*(1/x)
    apply (floorDiv_le _ hhi).trans
    push_cast
    rw [mul_one_div]
    apply (div_le_div_iff₀ hhiR hx0).2
    nlinarith [mul_le_mul_of_nonneg_left hx.2 hsR.le]
  · change (s : ℝ)*(1/x) ≤ (ceilDiv (s*s) I.lo : ℝ)
    apply le_trans _ (le_ceilDiv _ hlo)
    push_cast
    rw [mul_one_div]
    apply (div_le_div_iff₀ hx0 hloR).2
    nlinarith [mul_le_mul_of_nonneg_left hx.1 hsR.le]

/-- This composition is a sound division operation, without claiming bit-for-bit
equality with each optimized division branch in the Python implementation. -/
def divPos (s : ℤ) (I J : Interval) : Interval := mul s I (invPos s J)

theorem divPos_sound {s : ℤ} (hs : 0 < s) {I J : Interval} {x y : ℝ}
    (hlo : 0 < J.lo) (hx : Contains s I x) (hy : Contains s J y) :
    Contains s (divPos s I J) (x/y) := by
  simpa only [divPos, div_eq_mul_inv, one_div, one_mul] using
    mul_sound hs hx (invPos_sound hs hlo hy)

end FixedPoint
end Goldbach
