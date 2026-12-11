import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.GroupTheory.SpecificGroups.Alternating

set_option maxHeartbeats 400000

/- CrowdSharp 2D Pareto Frontier Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: CrowdSharp.Pareto.pareto_pred (c1 c2 : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_point : pareto_pred (<x_exact>) (<y_exact>) := ... inside `namespace CrowdSharp.Pareto` (standard axioms only)
   Submit Proof:     POST /api/pareto/submit (JSON `slug`: `par-b70-burnside-s4-vs-a5`) -/



namespace CrowdSharp.Pareto

/-- 2D Pareto Frontier Specification: Burnside–Wedderburn Order Frontier: |S₄| (c₁) vs. |A₅| (c₂) -/
noncomputable def pareto_pred (c1 c2 : ℝ) : Prop :=
  (∑ i : Fin 5, (![1, 1, 2, 3, 3] i : ℕ) ^ 2) = Fintype.card (Equiv.Perm (Fin 4)) ∧
  (∑ i : Fin 5, (![1, 3, 3, 4, 5] i : ℕ) ^ 2) = Fintype.card (alternatingGroup (Fin 5)) ∧
  c1 ≤ (Fintype.card (Equiv.Perm (Fin 4)) : ℝ) ∧
  c2 ≤ (Fintype.card (alternatingGroup (Fin 5)) : ℝ)

theorem target_point : pareto_pred (24) (60) := by
  have hS : Fintype.card (Equiv.Perm (Fin 4)) = 24 := by
    rw [Fintype.card_perm, Fintype.card_fin]
    decide
  have hA : Fintype.card (alternatingGroup (Fin 5)) = 60 := by
    rw [card_alternatingGroup, Fintype.card_fin]
    decide
  unfold pareto_pred
  rw [hS, hA]
  exact ⟨by decide, by decide, le_rfl, le_rfl⟩

end CrowdSharp.Pareto

set_option pp.fullNames true in
#print axioms CrowdSharp.Pareto.target_point
