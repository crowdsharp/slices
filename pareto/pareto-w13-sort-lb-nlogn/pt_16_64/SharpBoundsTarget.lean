import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Data.Finset.Insert

namespace CrowdSharp.Pareto

/-- 2D Pareto Frontier Specification: Elements n vs. n log₂ n Ceiling -/
noncomputable def pareto_pred (x y : ℝ) : Prop :=
  (4 : ℝ) ≤ x ∧ (8 : ℝ) ≤ y ∧ ∃ n ∈ ({4, 8, 16} : Finset ℕ), x ≤ (n : ℝ) ∧ ((n : ℝ) * Real.log (n : ℝ) / Real.log 2) ≤ y

end CrowdSharp.Pareto

namespace CrowdSharp.Pareto
theorem target_point : pareto_pred (16) (64) := by
  refine ⟨by norm_num,by norm_num,16,by simp,by norm_num,?_⟩
  apply (div_le_iff₀ (Real.log_pos (by norm_num : (1:ℝ)<2))).2
  have h : Real.log 16 = 4 * Real.log 2 := by
    rw [show (16:ℝ) = 2^4 by norm_num,Real.log_pow]
    norm_num
  norm_num only [Nat.cast_ofNat]
  rw [h]
  ring_nf <;> exact le_rfl
end CrowdSharp.Pareto

#print axioms CrowdSharp.Pareto.target_point
