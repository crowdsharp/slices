import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.NormNum

open scoped Classical

namespace CrowdSharp.Pareto

/-- 2D Pareto Frontier Specification — Half-Rank m vs. Uniform Boolean Matroid Central Whitney Number C(2m, m) (`pareto-w6-matroid-boolean-central-binomial`):
    2D half-rank m ∈ {2, 3, 4, 5} vs. central Whitney number C(2m, m). -/
noncomputable def pareto_pred (x y : ℝ) : Prop :=
  2 ≤ x ∧ 6 ≤ y ∧ ∃ m : ℕ, 2 ≤ m ∧ m ≤ 5 ∧ (m : ℝ) ≤ x ∧ y ≤ (Nat.choose (2 * m) m : ℝ)

end CrowdSharp.Pareto

namespace CrowdSharp.Pareto
theorem target_point : pareto_pred (5) (252) := by
  refine ⟨by norm_num,by norm_num,5,by decide,by decide,by norm_num,?_⟩
  have hc : Nat.choose (2*5) 5 = 252 := rfl
  rw [hc]
  norm_num
end CrowdSharp.Pareto

#print axioms CrowdSharp.Pareto.target_point
