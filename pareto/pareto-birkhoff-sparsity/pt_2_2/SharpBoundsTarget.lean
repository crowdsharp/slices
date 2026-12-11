import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Matrix.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith.Frontend
import Mathlib.Tactic.NormNum.Ineq

set_option maxHeartbeats 400000

/- CrowdSharp 2D Pareto Frontier Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: CrowdSharp.Pareto.pareto_pred (x y : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_point : pareto_pred (<x_exact>) (<y_exact>) := ... inside `namespace CrowdSharp.Pareto` (standard axioms only)
   Submit Proof:     POST /api/pareto/submit (JSON `slug`: `pareto-birkhoff-sparsity`) -/



namespace CrowdSharp.Pareto

/-- 2D Pareto Frontier Specification: Birkhoff Polytope Carathéodory Frontier: Dimension n vs. Max Permutations (n-1)² + 1 -/
noncomputable def pareto_pred (x y : ℝ) : Prop :=
  2 ≤ x ∧ 2 ≤ y ∧ ∃ (n : ℕ), 2 ≤ n ∧ x ≤ (n : ℝ) ∧ (((n - 1) ^ 2 + 1 : ℕ) : ℝ) ≤ y ∧ ∀ A : Matrix (Fin n) (Fin n) ℝ, (∀ i j, 0 ≤ A i j) → (∀ i, (∑ j, A i j) = 1) → (∀ j, (∑ i, A i j) = 1) → ∃ (m : ℕ) (w : Fin m → ℝ) (P : Fin m → Equiv.Perm (Fin n)), m ≤ (n - 1) ^ 2 + 1 ∧ (∀ k, 0 ≤ w k) ∧ (∑ k, w k) = 1 ∧ ∀ i j, A i j = ∑ k, w k * (if P k i = j then 1 else 0)

theorem target_point : pareto_pred (2) (2) := by
  refine ⟨le_rfl, le_rfl, 2, le_rfl, le_rfl, by norm_num, ?_⟩
  intro A hn hr hc
  have row0 := hr 0
  have row1 := hr 1
  have col0 := hc 0
  simp only [Fin.sum_univ_two] at row0 row1 col0
  let w : Fin 2 → ℝ := ![A 0 0, A 0 1]
  let P : Fin 2 → Equiv.Perm (Fin 2) := ![Equiv.refl _, Equiv.swap 0 1]
  refine ⟨2, w, P, by norm_num, ?_, ?_, ?_⟩
  · intro k
    fin_cases k
    · exact hn 0 0
    · exact hn 0 1
  · simpa only [Fin.sum_univ_two, w, Matrix.cons_val_zero, Matrix.cons_val_one] using row0
  · intro i j
    fin_cases i <;> fin_cases j <;>
      norm_num [w, P, Fin.sum_univ_two, Equiv.swap_apply_left, Equiv.swap_apply_right] <;>
      linarith

end CrowdSharp.Pareto

set_option pp.fullNames true in
#print axioms CrowdSharp.Pareto.target_point
