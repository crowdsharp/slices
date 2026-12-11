import Mathlib.Combinatorics.Derangements.Exponential
import Mathlib.Tactic.NormNum

set_option maxHeartbeats 400000

/- CrowdSharp 2D Pareto Frontier Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: CrowdSharp.Pareto.pareto_pred (x y : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_point : pareto_pred (<x_exact>) (<y_exact>) := ... inside `namespace CrowdSharp.Pareto` (standard axioms only)
   Submit Proof:     POST /api/pareto/submit (JSON `slug`: `pareto-derangement-convergence`) -/



namespace CrowdSharp.Pareto

/-- 2D Pareto Frontier Specification: Derangement Probability Convergence: n vs. |!n/n! - 1/e| -/
noncomputable def pareto_pred (x y : ℝ) : Prop :=
  3 ≤ x ∧ 0 < y ∧ ∃ (n : ℕ), 3 ≤ n ∧ x ≤ (n : ℝ) ∧ |((((Finset.univ : Finset (Equiv.Perm (Fin n))).filter (fun σ => ∀ i, σ i ≠ i)).card : ℝ) / (Nat.factorial n : ℝ)) - Real.exp (-1)| ≤ y

theorem target_point : pareto_pred (1000000) (1/1000000000000) := by
  classical
  have hy : 0 < (1 / 1000000000000 : ℝ) := by norm_num
  refine ⟨by norm_num, hy, ?_⟩
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp numDerangements_tendsto_inv_e _ hy
  let n := max N 1000000
  have hn : 1000000 ≤ n := le_max_right ..
  refine ⟨n, by omega, by exact_mod_cast hn, ?_⟩
  have hcard := card_derangements_fin_eq_numDerangements (n := n)
  change Fintype.card {σ : Equiv.Perm (Fin n) // σ ∈ derangements (Fin n)} = _ at hcard
  rw [Fintype.card_subtype] at hcard
  have hfilter : ((Finset.univ : Finset (Equiv.Perm (Fin n))).filter (fun σ => ∀ i, σ i ≠ i)) =
      Finset.univ.filter (fun σ => σ ∈ derangements (Fin n)) := by
    ext σ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, derangements, Set.mem_setOf_eq]
  rw [hfilter]
  rw [hcard]
  exact le_of_lt (by simpa only [Real.dist_eq] using hN n (le_max_left ..))

end CrowdSharp.Pareto

set_option pp.fullNames true in
#print axioms CrowdSharp.Pareto.target_point
