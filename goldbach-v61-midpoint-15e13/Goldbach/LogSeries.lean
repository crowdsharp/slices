import Goldbach.ExpEvaluator
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! Positive odd-power logarithm series and the exact remainder constant
used by the 26-term atanh evaluator. -/
open scoped BigOperators
namespace Goldbach
namespace Logarithm

noncomputable def logRatio (y : ℝ) : ℝ := Real.log (1+y)-Real.log (1-y)
noncomputable def logTerm (y : ℝ) (n : ℕ) : ℝ := 2*y^(2*n+1)/(2*n+1 : ℕ)
noncomputable def logPartial (y : ℝ) (n : ℕ) : ℝ :=
  ∑ j ∈ Finset.range n, logTerm y j

theorem logTerm_nonneg {y : ℝ} (hy : 0 ≤ y) (n : ℕ) : 0 ≤ logTerm y n := by
  unfold logTerm
  positivity

theorem log_hasSum {y : ℝ} (hy : |y| < 1) : HasSum (logTerm y) (logRatio y) := by
  convert Real.hasSum_log_sub_log_of_abs_lt_one hy using 1
  ext n
  simp only [logTerm, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
  ring_nf

theorem logPartial_le {y : ℝ} (hy : 0 ≤ y) (hy1 : y < 1) (n : ℕ) :
    logPartial y n ≤ logRatio y := by
  have h := log_hasSum (by rwa [abs_of_nonneg hy])
  rw [← h.tsum_eq]
  exact h.summable.sum_le_tsum _ (fun j _ => logTerm_nonneg hy j)

theorem log_tail_term_bound {y : ℝ} (hy : 0 ≤ y) (hy3 : y ≤ 1/3) (n j : ℕ) :
    logTerm y (j+n) ≤ (2*y^(2*n+1)/(2*n+1 : ℕ))*(1/9 : ℝ)^j := by
  have hp : y^2 ≤ (1/9 : ℝ) := by nlinarith
  have he : y^(2*(j+n)+1) = y^(2*n+1)*(y^2)^j := by
    rw [← pow_mul, ← pow_add]
    congr 1
    omega
  unfold logTerm
  rw [he]
  calc
    2*(y^(2*n+1)*(y^2)^j)/(2*(j+n)+1 : ℕ)
      ≤ 2*(y^(2*n+1)*(y^2)^j)/(2*n+1 : ℕ) := by
        apply div_le_div_of_nonneg_left (by positivity) (by positivity)
        exact_mod_cast (show 2*n+1 ≤ 2*(j+n)+1 by omega)
    _ ≤ (2*y^(2*n+1)/(2*n+1 : ℕ))*(1/9 : ℝ)^j := by
      rw [← mul_assoc, mul_div_right_comm]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sq_nonneg y) hp j) (by positivity)

/-- The geometric tail is bounded by 9/4 times the first omitted odd power
 divided by its degree. -/
theorem log_remainder {y : ℝ} (hy : 0 ≤ y) (hy3 : y ≤ 1/3) (n : ℕ) :
    logPartial y n ≤ logRatio y ∧
    logRatio y ≤ logPartial y n + (9/4 : ℝ)*y^(2*n+1)/(2*n+1 : ℕ) := by
  have hy1 : y < 1 := by linarith
  have hs := log_hasSum (by rwa [abs_of_nonneg hy])
  have ht := hs.summable.sum_add_tsum_nat_add n
  have hi : Function.Injective (fun j : ℕ => j+n) := fun _ _ h => Nat.add_right_cancel h
  have hg := (hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1/9)
    (by norm_num : (1/9 : ℝ) < 1)).mul_left (2*y^(2*n+1)/(2*n+1 : ℕ))
  have hb := (hs.summable.comp_injective hi).tsum_le_tsum
    (fun j => log_tail_term_bound hy hy3 n j) hg.summable
  simp only [Function.comp_apply] at hb
  rw [hg.tsum_eq] at hb
  rw [hs.tsum_eq] at ht
  change logPartial y n + _ = logRatio y at ht
  refine ⟨logPartial_le hy hy1 n, ?_⟩
  have he : (2*y^(2*n+1)/(2*n+1 : ℕ))*(1-(1/9 : ℝ))⁻¹ =
      (9/4 : ℝ)*y^(2*n+1)/(2*n+1 : ℕ) := by ring_nf
  rw [he] at hb
  linarith

theorem log26_remainder {y : ℝ} (hy : 0 ≤ y) (hy3 : y ≤ 1/3) :
    logPartial y 26 ≤ logRatio y ∧
    logRatio y ≤ logPartial y 26 + 9*y^53/212 := by
  have h := log_remainder hy hy3 26
  norm_num at h
  convert h using 1
  ring_nf

end Logarithm
end Goldbach
