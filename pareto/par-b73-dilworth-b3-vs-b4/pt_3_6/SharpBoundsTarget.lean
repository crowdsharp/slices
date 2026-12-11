import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.NormNum.Ineq

set_option maxHeartbeats 400000

/- CrowdSharp 2D Pareto Frontier Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: CrowdSharp.Pareto.pareto_pred (c1 c2 : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_point : pareto_pred (<x_exact>) (<y_exact>) := ... inside `namespace CrowdSharp.Pareto` (standard axioms only)
   Submit Proof:     POST /api/pareto/submit (JSON `slug`: `par-b73-dilworth-b3-vs-b4`) -/



namespace CrowdSharp.Pareto

/-- 2D Pareto Frontier Specification: Boolean Lattice Sperner–Dilworth Width Frontier: B₃ (c₁) vs. B₄ (c₂) -/
noncomputable def pareto_pred (c1 c2 : ℝ) : Prop :=
  (∃ A : Finset (Finset (Fin 3)), (∀ U ∈ A, ∀ V ∈ A, U ⊆ V → U = V) ∧ c1 ≤ (A.card : ℝ)) ∧ (∃ B : Finset (Finset (Fin 4)), (∀ U ∈ B, ∀ V ∈ B, U ⊆ V → U = V) ∧ c2 ≤ (B.card : ℝ))

theorem target_point : pareto_pred (3) (6) := by
  let X := (Finset.univ : Finset (Fin 3)).powersetCard 1
  let Y := (Finset.univ : Finset (Fin 4)).powersetCard 2
  have hd {α : Type} [DecidableEq α] (S : Finset α) (n : ℕ) :
      ∀ U ∈ S.powersetCard n, ∀ V ∈ S.powersetCard n, U ⊆ V → U = V := by
    intro U hU V hV hUV
    have h := (Finset.mem_powersetCard.mp hU).2.trans (Finset.mem_powersetCard.mp hV).2.symm
    exact Finset.eq_of_subset_of_card_le hUV h.ge
  refine ⟨⟨X, hd _ _, ?_⟩, ⟨Y, hd _ _, ?_⟩⟩
  · simp only [X, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    norm_num
  · simp only [Y, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    have h : Nat.choose 4 2 = 6 := rfl
    rw [h]
    norm_num

end CrowdSharp.Pareto

set_option pp.fullNames true in
#print axioms CrowdSharp.Pareto.target_point
