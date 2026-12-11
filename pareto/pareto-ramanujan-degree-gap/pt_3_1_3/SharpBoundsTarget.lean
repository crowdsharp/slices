import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum.Inv
import Mathlib.Tactic.NormNum.Ineq
import Mathlib.Tactic.Ring.RingNF

set_option maxHeartbeats 400000

/- CrowdSharp 2D Pareto Frontier Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: CrowdSharp.Pareto.pareto_pred (x y : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_point : pareto_pred (<x_exact>) (<y_exact>) := ... inside `namespace CrowdSharp.Pareto` (standard axioms only)
   Submit Proof:     POST /api/pareto/submit (JSON `slug`: `pareto-ramanujan-degree-gap`) -/



namespace CrowdSharp.Pareto

/-- 2D Pareto Frontier Specification: Ramanujan Graph Trade-off: Degree d vs. Normalized Second Eigenvalue λ_2 / d -/
noncomputable def pareto_pred (x y : ℝ) : Prop :=
  3 ≤ x ∧ 0 < y ∧ ∃ (n d : ℕ) (adj : Fin n → Fin n → Bool), 4 ≤ n ∧ 3 ≤ d ∧ (d : ℝ) ≤ x ∧ (∀ u, adj u u = false) ∧ (∀ u v, adj u v = adj v u) ∧ (∀ u, (Finset.univ.filter (fun v => adj u v = true)).card = d) ∧ ∀ f : Fin n → ℝ, (∑ u, f u) = 0 → |∑ u, ∑ v, (if adj u v then (1 : ℝ) else 0) * f u * f v| ≤ y * (d : ℝ) * ∑ u, (f u) ^ 2

theorem target_point : pareto_pred (3) (1/3) := by
  let adj (u v : Fin 4) : Bool := decide (u ≠ v)
  refine ⟨le_rfl, by norm_num, 4, 3, adj, le_rfl, le_rfl, by norm_num, ?_, ?_, ?_, ?_⟩
  · intro u
    simp only [adj, ne_eq, not_true_eq_false, decide_false]
  · intro u v
    simp only [adj, ne_comm]
  · intro u
    fin_cases u <;> decide
  · intro f hf
    have hid : (∑ u, ∑ v, (if adj u v then (1 : ℝ) else 0) * f u * f v) =
        (∑ u, f u) ^ 2 - ∑ u, (f u) ^ 2 := by
      norm_num [adj, Fin.sum_univ_succ]
      ring
    have hn : 0 ≤ ∑ u, (f u)^2 := Finset.sum_nonneg fun u _ => sq_nonneg _
    rw [hid, hf, zero_pow (by decide : 2 ≠ 0), zero_sub, abs_neg, abs_of_nonneg hn]
    have ht : (1 / 3 : ℝ) * (↑(3 : ℕ) : ℝ) = 1 := by norm_num
    rw [ht, one_mul]

end CrowdSharp.Pareto

set_option pp.fullNames true in
#print axioms CrowdSharp.Pareto.target_point
