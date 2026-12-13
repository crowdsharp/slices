import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace SharpBounds

/-- Karatsuba multiplication exponent `log 3 / log 2 ≤ C` (`C ≈ 1.584963`). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  let a : ℝ := 3
  let b : ℝ := 2
  (∑ j ∈ Finset.range 12, (1 : ℕ)) = 12 ∧
  (Real.log a / Real.log b ≤ C)

end SharpBounds

namespace SharpBounds

private theorem l2_1 : ((693147180559945309:ℝ)/1000000000000000000) ≤ Real.log ((2:ℝ)/1) ∧
    Real.log ((2:ℝ)/1) ≤ ((69314718055994531:ℝ)/100000000000000000) := by
  have h := Real.abs_log_sub_add_sum_range_le (x := (1:ℝ)/2) (by norm_num) 72
  norm_num [Finset.sum_range_succ] at h
  rw [abs_le] at h

  have he : Real.log (1/2:ℝ) = -Real.log 2 := by
    rw [one_div, Real.log_inv]
  rw [he] at h
  norm_num
  constructor <;> linarith only [h.1,h.2]

private theorem l3_1 : ((1098612288668109683:ℝ)/1000000000000000000) ≤ Real.log ((3:ℝ)/1) ∧
    Real.log ((3:ℝ)/1) ≤ ((10986122886681097:ℝ)/10000000000000000) := by
  have h := Real.abs_log_sub_add_sum_range_le (x := (1:ℝ)/4) (by norm_num) 72
  norm_num [Finset.sum_range_succ] at h
  rw [abs_le] at h

  have hex : Real.log ((3:ℝ)/1) = ((2:ℕ):ℝ)*Real.log 2 + Real.log ((3:ℝ)/4) := by
    rw [← Real.log_pow,← Real.log_mul (by norm_num) (by norm_num)]
    norm_num
  rw [hex]
  have h2 := l2_1
  norm_num at h2
  norm_num
  constructor <;> linarith only [h.1,h.2,h2.1,h2.2]

private theorem logRatio : Real.log ((3:ℝ)/1) / Real.log ((2:ℝ)/1) ≤ ((1584962500721157:ℝ)/1000000000000000) := by
  apply (div_le_iff₀ (Real.log_pos (by norm_num))).mpr
  have hmon := mul_le_mul_of_nonneg_left l2_1.1 (by norm_num : 0 ≤ (1584962500721157:ℝ)/1000000000000000)
  linarith only [hmon,l3_1.2]

theorem target_bound : target_pred (1584962500721157/1000000000000000) := by
  unfold target_pred
  dsimp only
  refine ⟨by simp,?_⟩
  convert logRatio using 1 <;> norm_num

end SharpBounds

#print axioms SharpBounds.target_bound
