import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace SharpBounds

/-- Random 3-SAT first-moment unsatisfiability threshold `log 2 / log (8/7) ≤ C` (`≈ 5.190894`). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  let p : ℝ := (7 : ℝ) / 8
  (∑ j ∈ Finset.range 22, (1 : ℕ)) = 22 ∧
  (Real.log 2 / Real.log (1 / p) ≤ C)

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

private theorem l8_7 : ((133531392624522623:ℝ)/1000000000000000000) ≤ Real.log ((8:ℝ)/7) ∧
    Real.log ((8:ℝ)/7) ≤ ((1043214004879083:ℝ)/7812500000000000) := by
  have h := Real.abs_log_sub_add_sum_range_le (x := (-1:ℝ)/7) (by norm_num) 72
  norm_num [Finset.sum_range_succ] at h
  rw [abs_le] at h
  norm_num
  constructor <;> linarith only [h.1,h.2]

private theorem logRatio : Real.log ((2:ℝ)/1) / Real.log ((8:ℝ)/7) ≤ ((324430816855277:ℝ)/62500000000000) := by
  apply (div_le_iff₀ (Real.log_pos (by norm_num))).mpr
  have hmon := mul_le_mul_of_nonneg_left l8_7.1 (by norm_num : 0 ≤ (324430816855277:ℝ)/62500000000000)
  linarith only [hmon,l2_1.2]

theorem target_bound : target_pred (324430816855277/62500000000000) := by
  unfold target_pred
  dsimp only
  refine ⟨by simp,?_⟩
  convert logRatio using 1 <;> norm_num

end SharpBounds

#print axioms SharpBounds.target_bound
