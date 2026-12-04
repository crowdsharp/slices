import Goldbach.RankinErrorRefinement

/-! Exact fixed-point operations used by the positive-series recurrences.
These are pure mathematical models; no Python interpreter is trusted. -/
open scoped BigOperators
namespace Goldbach
namespace FixedPoint

theorem contains_ordered {s : ℤ} {I : Interval} {x : ℝ} (hx : Contains s I x) :
    I.lo ≤ I.hi := by exact_mod_cast hx.1.trans hx.2

theorem contains_bounds {s : ℤ} (hs : 0 < s) {I : Interval} {x : ℝ}
    (hx : Contains s I x) : (I.lo : ℝ)/(s : ℝ) ≤ x ∧ x ≤ (I.hi : ℝ)/(s : ℝ) := by
  have hsR : (0 : ℝ) < s := by exact_mod_cast hs
  exact ⟨(div_le_iff₀ hsR).mpr (by simpa [mul_comm] using hx.1),
    (le_div_iff₀ hsR).mpr (by simpa [mul_comm] using hx.2)⟩

/-- The nonnegative multiplication shortcut in IVal.__mul__. -/
def mulCode (s : ℤ) (I J : Interval) : Interval :=
  if 0 ≤ I.lo ∧ 0 ≤ J.lo then
    ⟨I.lo*J.lo/s, ceilDiv (I.hi*J.hi) s⟩ else mul s I J

theorem mulCode_eq_mul (s : ℤ) (I J : Interval) (hI : I.lo ≤ I.hi) (hJ : J.lo ≤ J.hi) :
    mulCode s I J = mul s I J := by
  unfold mulCode
  split_ifs with h
  · have hIhi : 0 ≤ I.hi := h.1.trans hI
    have hJhi : 0 ≤ J.hi := h.2.trans hJ
    have hab := mul_le_mul_of_nonneg_left hJ h.1
    have hac := mul_le_mul_of_nonneg_right hI h.2
    have hbd := mul_le_mul_of_nonneg_right hI hJhi
    have hcd := mul_le_mul_of_nonneg_left hJ hIhi
    simp only [mul, mulLower, mulUpper, min_eq_left hab, min_eq_left hcd,
      min_eq_left hac, max_eq_right hab, max_eq_right hcd, max_eq_right hbd]
  · rfl

theorem mulCode_sound {s : ℤ} (hs : 0 < s) {I J : Interval} {x y : ℝ}
    (hx : Contains s I x) (hy : Contains s J y) : Contains s (mulCode s I J) (x*y) := by
  rw [mulCode_eq_mul s I J (contains_ordered hx) (contains_ordered hy)]
  exact mul_sound hs hx hy

/-- Division by an exact positive integer, with the common scale cancelled. -/
def divInt (I : Interval) (n : ℤ) : Interval := ⟨I.lo/n, ceilDiv I.hi n⟩

theorem divInt_scaled_eq {s : ℤ} (hs : 0 < s) (I : Interval) (n : ℤ) :
    (⟨I.lo*s/(n*s), ceilDiv (I.hi*s) (n*s)⟩ : Interval) = divInt I n := by
  simp only [divInt, ceilDiv, neg_mul_eq_neg_mul, Int.mul_ediv_mul_of_pos_left _ _ hs]

theorem divInt_sound {s n : ℤ} (hn : 0 < n) {I : Interval} {x : ℝ}
    (hx : Contains s I x) : Contains s (divInt I n) (x/(n : ℝ)) := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  constructor
  · change ((I.lo/n : ℤ) : ℝ) ≤ (s : ℝ)*(x/(n : ℝ))
    rw [← mul_div_assoc]
    exact (floorDiv_le I.lo hn).trans (div_le_div_of_nonneg_right hx.1 hnR.le)
  · change (s : ℝ)*(x/(n : ℝ)) ≤ (ceilDiv I.hi n : ℝ)
    rw [← mul_div_assoc]
    exact (div_le_div_of_nonneg_right hx.2 hnR.le).trans (le_ceilDiv I.hi hn)

def sumInterval {ι : Type*} (P : Finset ι) (I : ι → Interval) : Interval :=
  ⟨∑ p ∈ P, (I p).lo, ∑ p ∈ P, (I p).hi⟩

theorem sumInterval_sound {ι : Type*} {s : ℤ} (P : Finset ι) (I : ι → Interval)
    (x : ι → ℝ) (hx : ∀ p ∈ P, Contains s (I p) (x p)) :
    Contains s (sumInterval P I) (∑ p ∈ P, x p) := by
  constructor
  · change ((∑ p ∈ P, (I p).lo : ℤ) : ℝ) ≤ (s : ℝ)*∑ p ∈ P, x p
    push_cast
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum (fun p hp => (hx p hp).1)
  · change (s : ℝ)*(∑ p ∈ P, x p) ≤ ((∑ p ∈ P, (I p).hi : ℤ) : ℝ)
    push_cast
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum (fun p hp => (hx p hp).2)

/-- A point interval at its exact scaled real value. -/
def point (a : ℤ) : Interval := ⟨a,a⟩

theorem point_sound {s : ℤ} (hs : 0 < s) (a : ℤ) :
    Contains s (point a) ((a : ℝ)/(s : ℝ)) := by
  have hsR : (s : ℝ) ≠ 0 := by exact_mod_cast ne_of_gt hs
  simp [Contains, point, mul_div_cancel₀ _ hsR]

/-- The zero-coefficient shortcut contributes exactly zero even if the other
interval is not nonnegative. -/
theorem mulCode_zero_left (s : ℤ) (I : Interval) : mulCode s (point 0) I = point 0 := by
  simp [mulCode, point, mul, mulLower, mulUpper, ceilDiv]

end FixedPoint
end Goldbach
