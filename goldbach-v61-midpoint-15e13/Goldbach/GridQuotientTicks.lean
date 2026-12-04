import Goldbach.GridDensityTicks

/-! Positive-denominator scaled quotients and the clipped reciprocal gap. -/
set_option Elab.async false
noncomputable section
namespace Goldbach
namespace LogGridDP
open FixedPoint LogDP

def quotientUpper (s u b : ℤ) : ℤ := ceilDiv (u*s) b
def inverseGapUpper (s b : ℤ) : ℤ := max 0 (quotientUpper s s b-s)

theorem quotientUpper_nonneg {s u b : ℤ} (hs : 0 < s) (hu : 0 ≤ u) (hb : 0 < b) :
    0 ≤ quotientUpper s u b := ceilDiv_nonneg_num (mul_nonneg hu hs.le) hb

theorem scaled_quotient_upper {s u b : ℤ} (hs : 0 < s) (hb : 0 < b)
    {x y : ℝ} (hx : 0 ≤ x) (hu : x ≤ (u : ℝ)/(s : ℝ)) (hy : (b : ℝ)/(s : ℝ) ≤ y) :
    x/y ≤ (quotientUpper s u b : ℝ)/(s : ℝ) := by
  have hsR : (0 : ℝ) < s := by exact_mod_cast hs
  have hbR : (0 : ℝ) < b := by exact_mod_cast hb
  have hd := div_pos hbR hsR
  have hu0 : 0 ≤ (u : ℝ)/(s : ℝ) := hx.trans hu
  calc
    x/y ≤ ((u : ℝ)/(s : ℝ))/y := div_le_div_of_nonneg_right hu (hd.trans_le hy).le
    _ ≤ ((u : ℝ)/(s : ℝ))/((b : ℝ)/(s : ℝ)) := div_le_div_of_nonneg_left hu0 hd hy
    _ = (u : ℝ)/(b : ℝ) := by field_simp
    _ ≤ _ := (le_div_iff₀ hsR).mpr (by
      simpa only [quotientUpper,Int.cast_mul,mul_div_assoc,mul_comm] using (rational_sound s u hb).2)

theorem inverseGapUpper_nonneg (s b : ℤ) : 0 ≤ inverseGapUpper s b := le_max_left _ _

theorem inverse_gap_upper {s b : ℤ} (hs : 0 < s) (hb : 0 < b) {y : ℝ}
    (hy : (b : ℝ)/(s : ℝ) ≤ y) : max 0 (1/y-1) ≤ (inverseGapUpper s b : ℝ)/(s : ℝ) := by
  have hsR : (0 : ℝ) < s := by exact_mod_cast hs
  have h := scaled_quotient_upper hs hb (by norm_num : (0 : ℝ) ≤ 1)
    (by simp [hsR.ne'] : (1 : ℝ) ≤ (s : ℝ)/(s : ℝ)) hy
  unfold inverseGapUpper
  rw [Int.cast_max,Int.cast_zero,Int.cast_sub,← max_div_div_right hsR.le,zero_div]
  apply max_le_max le_rfl
  have he : ((quotientUpper s s b : ℝ)-(s : ℝ))/(s : ℝ) =
      (quotientUpper s s b : ℝ)/(s : ℝ)-1 := by rw [sub_div,div_self hsR.ne']
  rw [he]
  linarith

theorem normalized_inverse_gap_upper {s b : ℤ} (hs : 0 < s) (hb : 0 < b)
    {P : Finset ℕ} {W : ℝ} (hB : (b : ℝ)/(s : ℝ) ≤ normalizedJ P W) :
    1/normalizedJ P W-1 ≤ (inverseGapUpper s b : ℝ)/(s : ℝ) :=
  (le_max_right _ _).trans (inverse_gap_upper hs hb hB)

end LogGridDP
end Goldbach
