import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.NormNum

namespace CrowdSharp.Pareto

/-- 2D Pareto Frontier Specification: Sperner Antichain Density: Dimension n vs. C(n, ⌊n/2⌋) / 2^n -/
noncomputable def pareto_pred (x y : ℝ) : Prop :=
  2 ≤ x ∧ 0 < y ∧ ∃ (n : ℕ) (A : Finset (Finset (Fin n))), 2 ≤ n ∧ x ≤ (n : ℝ) ∧ (∀ X ∈ A, ∀ Y ∈ A, X ⊆ Y → X = Y) ∧ y * (2 : ℝ) ^ n ≤ (A.card : ℝ)

end CrowdSharp.Pareto

namespace CrowdSharp.Pareto

theorem target_point : pareto_pred 8 (35 / 128) := by
  let A := (Finset.univ : Finset (Fin 8)).powersetCard 4
  refine ⟨by norm_num, by norm_num, 8, A, by norm_num, by norm_num, ?_, ?_⟩
  · intro X hX Y hY hXY
    exact Finset.eq_of_subset_of_card_le hXY
      (le_of_eq ((Finset.mem_powersetCard.mp hY).2.trans (Finset.mem_powersetCard.mp hX).2.symm))
  · have hA : A.card = 70 := by
      rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
      decide
    rw [hA]
    norm_num

end CrowdSharp.Pareto

#print axioms CrowdSharp.Pareto.target_point
