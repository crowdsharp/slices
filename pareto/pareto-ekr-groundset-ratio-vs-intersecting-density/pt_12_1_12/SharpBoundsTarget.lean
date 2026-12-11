import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Card
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

open scoped Classical

namespace CrowdSharp.Pareto

/-- 2D Pareto Frontier Specification — Erdős–Ko–Rado Sparsity Ratio n / k vs. Maximum Intersecting k-Family Density |ℱ| / C(n, k) (`pareto-ekr-groundset-ratio-vs-intersecting-density`):
    2D ground-set sparsity n/k vs. intersecting k-family fraction |ℱ|/C(n,k) Pareto frontier over 1 ≤ k, 2k ≤ n ≤ 12. -/
noncomputable def pareto_pred (x y : ℝ) : Prop :=
  2 ≤ x ∧ 0 < y ∧
  ∃ (n k : ℕ) (F : Finset (Finset (Fin n))),
    1 ≤ k ∧ 2 * k ≤ n ∧ n ≤ 12 ∧
    (∀ A ∈ F, A.card = k) ∧
    (∀ A ∈ F, ∀ B ∈ F, (A ∩ B).Nonempty) ∧
    x ≤ (n : ℝ) / (k : ℝ) ∧
    y ≤ (F.card : ℝ) / (Nat.choose n k : ℝ)

end CrowdSharp.Pareto

namespace CrowdSharp.Pareto
theorem target_point : pareto_pred (12) (1/12) := by
  let F : Finset (Finset (Fin 12)) := {{0}}
  refine ⟨by norm_num,by norm_num,12,1,F,by decide,by decide,le_rfl,?_,?_,?_,?_⟩
  · simp [F]
  · simp [F]
  · norm_num
  · norm_num [F]
end CrowdSharp.Pareto

#print axioms CrowdSharp.Pareto.target_point
