import Mathlib.Basic.Real.Basic
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.NormNum

namespace CrowdSharp.Pareto

/-- 2D Pareto Frontier Specification: Scale n vs. v_17(n!) -/
noncomputable def pareto_pred (x y : ℝ) : Prop :=
  (17 : ℝ) ≤ x ∧ (1 : ℝ) ≤ y ∧ ∃ n ∈ ({17, 34, 289} : Finset ℕ), x ≤ (n : ℝ) ∧ (((padicValNat 17 (Nat.factorial n)) : ℝ)) ≤ y

end CrowdSharp.Pareto

namespace CrowdSharp.Pareto
theorem target_point : pareto_pred (289) (18) := by
  letI : Fact (Nat.Prime 17) := ⟨by norm_num⟩
  have hval : padicValNat 17 (Nat.factorial 289) = 18 := by
    rw [Nat.padicValNat_def,multiplicity_factorial (b:=3) (by decide : Nat.log 17 289 < 3)]
    have hi : Finset.Ico 1 (3:ℕ) = {1,2} := by decide
    rw [hi]
    norm_num
  refine ⟨by norm_num,by norm_num,289,by simp,by norm_num,?_⟩
  norm_num [hval]
end CrowdSharp.Pareto

#print axioms CrowdSharp.Pareto.target_point
