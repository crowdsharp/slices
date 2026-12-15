import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

namespace SharpBounds

/-- Berry–Esseen universal constant lower-envelope benchmark: `C ≥ (√10 + 3) / (6 √(2π))` (Esseen's exact lower bound ≈ 0.40973). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  0 < C ∧
  (Real.sqrt 10 + 3) / (6 * Real.sqrt (2 * Real.pi)) ≤ C ∧
  ∀ (p : ℝ), p ∈ Set.Ioo (0 : ℝ) 1 →
    (p ^ 2 + (1 - p) ^ 2) / Real.sqrt (p * (1 - p)) ≥ 0


theorem target_bound : target_pred (409732183703 / 1000000000000) := by
  unfold target_pred
  refine ⟨by norm_num, ?_, ?_⟩
  · have hp : (0 : ℝ) ≤ 2 * Real.pi := by positivity
    have hs : (2.506628274631 : ℝ) ≤ Real.sqrt (2 * Real.pi) := by
      apply (sq_le_sq₀ (by norm_num) (Real.sqrt_nonneg _)).mp
      rw [Real.sq_sqrt hp]
      linarith only [Real.pi_gt_d20]
    have ht : Real.sqrt 10 ≤ (3.16227766016838 : ℝ) := by
      apply (sq_le_sq₀ (Real.sqrt_nonneg _) (by norm_num)).mp
      rw [Real.sq_sqrt (by norm_num)] <;> norm_num
    apply (div_le_iff₀ (show 0 < 6 * Real.sqrt (2 * Real.pi) by positivity)).mpr
    linarith only [hs,ht]
  · intro p _
    exact div_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) (Real.sqrt_nonneg _)

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
