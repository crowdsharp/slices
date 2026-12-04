import Goldbach.Rung6DeletionCosts
import Goldbach.PrimeRatioAssembly
import Goldbach.FiniteRichertPenalty

/-! Certified log-ratio rows bound Richert weights through a rational
upper envelope for the logarithmic cutoff. All tick rounding is outward. -/
set_option Elab.async false
open scoped BigOperators
noncomputable section
namespace Goldbach
namespace SourcePower
namespace Rung6
namespace Budget
open FixedPoint RankinSeries

def weightTicks (s a : ℤ) : ℤ := max 0 (s-(12*a)/13)
def reciprocalTicks (s : ℤ) (row : ℕ × Interval) : ℤ := ceilDiv (weightTicks s row.2.lo) row.1

theorem log45200_envelope : Real.log 45200 ≤ (13/12 : ℝ)*Real.log 20000 := by
  have h := Real.strictMonoOn_log.monotoneOn
    (show (0 : ℝ) < 45200^12 by positivity) (show (0 : ℝ) < 20000^13 by positivity)
    (show (45200 : ℝ)^12 ≤ 20000^13 by norm_num)
  rw [Real.log_pow,Real.log_pow] at h
  norm_num at h
  linarith

theorem ratio_weight_upper {A : ℝ} (hA : 0 < A) (hupper : A ≤ (13/12 : ℝ)*Real.log 20000)
    {p : ℕ} (hp : 1 ≤ p) {x : ℝ} (hx : x ≤ Cutoff.ratio 20000 p) :
    richertWeight A p ≤ max 0 (1-(12/13 : ℝ)*x) := by
  have hpR : (1 : ℝ) ≤ p := by exact_mod_cast hp
  have hlog : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg hpR
  have h20 : 0 < Real.log (20000 : ℝ) := Real.log_pos (by norm_num)
  have hdiv := div_le_div_of_nonneg_left hlog hA hupper
  have he : Real.log (p : ℝ)/((13/12 : ℝ)*Real.log 20000) = (12/13 : ℝ)*Cutoff.ratio 20000 p := by
    unfold Cutoff.ratio
    ring
  rw [he] at hdiv
  unfold richertWeight
  apply max_le_max le_rfl
  linarith

theorem weightTicks_nonneg (s a : ℤ) : 0 ≤ weightTicks s a := le_max_left _ _

theorem weightTicks_upper {s a : ℤ} (hs : 0 < s) :
    max 0 (1-(12/13 : ℝ)*((a : ℝ)/(s : ℝ))) ≤ (weightTicks s a : ℝ)/(s : ℝ) := by
  have hsR : (0 : ℝ) < s := by exact_mod_cast hs
  have hf := floorDiv_le (12*a) (by norm_num : (0 : ℤ) < 13)
  unfold weightTicks
  rw [Int.cast_max,Int.cast_zero,Int.cast_sub,← max_div_div_right hsR.le,zero_div]
  apply max_le_max le_rfl
  apply (le_div_iff₀ hsR).mpr
  push_cast at hf
  calc
    (1-(12/13 : ℝ)*((a : ℝ)/(s : ℝ)))*(s : ℝ) = (s : ℝ)-(12*(a : ℝ))/13 := by field_simp; ring
    _ ≤ _ := sub_le_sub_left hf _

theorem row_weight_upper {s : ℤ} (hs : 0 < s) {A : ℝ} (hA : 0 < A)
    (hupper : A ≤ Real.log 45200) {row : ℕ × Interval} (hp : 1 ≤ row.1)
    (hr : Contains s row.2 (Cutoff.ratio 20000 row.1)) :
    richertWeight A row.1 ≤ (weightTicks s row.2.lo : ℝ)/(s : ℝ) :=
  (ratio_weight_upper hA (hupper.trans log45200_envelope) hp (contains_bounds hs hr).1).trans
    (weightTicks_upper hs)

theorem row_reciprocal_upper {s : ℤ} (hs : 0 < s) {A : ℝ} (hA : 0 < A)
    (hupper : A ≤ Real.log 45200) {row : ℕ × Interval} (hp : 0 < row.1)
    (hr : Contains s row.2 (Cutoff.ratio 20000 row.1)) :
    richertWeight A row.1/(row.1 : ℝ) ≤ (reciprocalTicks s row : ℝ)/(s : ℝ) := by
  have hsR : (0 : ℝ) < s := by exact_mod_cast hs
  have hpR : (0 : ℝ) < row.1 := by exact_mod_cast hp
  have hc := le_ceilDiv (weightTicks s row.2.lo) (by exact_mod_cast hp : (0 : ℤ) < row.1)
  apply (div_le_div_of_nonneg_right (row_weight_upper hs hA hupper (by omega) hr) hpR.le).trans
  apply (le_div_iff₀ hsR).mpr
  have he : ((weightTicks s row.2.lo : ℝ)/(s : ℝ))/(row.1 : ℝ)*(s : ℝ) =
      (weightTicks s row.2.lo : ℝ)/(row.1 : ℝ) := by field_simp; ring
  rw [he]
  exact hc

end Budget
end Rung6
end SourcePower
end Goldbach
