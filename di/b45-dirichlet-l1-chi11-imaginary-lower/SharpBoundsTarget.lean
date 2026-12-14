import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.NormNum

namespace SharpBounds

/-- Imaginary Quadratic Dirichlet Value L(1, χ_{−11}) = π / √11 ≥ C (Class Number h(−11) = 1 Non-Siegel Floor) (`pi / sqrt(11) = L(1, chi_{-11}) >= C  (9/10 -> sharp 0.947225825...)`). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  let u : ℝ := Real.pi / Real.sqrt 11
  (∑ j ∈ Finset.range 14, (1 : ℕ)) = 14 ∧
  (C ≤ u)

theorem target_bound : target_pred (37889033 / 40000000) := by
  refine ⟨by simp, ?_⟩
  change (37889033 / 40000000 : ℝ) ≤ Real.pi / Real.sqrt 11
  have hs : Real.sqrt 11 ≤ (331662479036 / 100000000000 : ℝ) := by
    exact (Real.sqrt_le_iff).2 ⟨by norm_num, by norm_num⟩
  rw [le_div_iff₀ (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 11))]
  exact (mul_le_mul_of_nonneg_left hs (by norm_num)).trans
    ((by norm_num : (37889033 / 40000000 : ℝ) * (331662479036 / 100000000000 : ℝ) ≤
      3.14159265358979323846).trans Real.pi_gt_d20.le)

#print axioms target_bound

end SharpBounds
