import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Order.Monoid.Unbundled.Pow
import Mathlib.Tactic.NormNum.Ineq

set_option maxHeartbeats 400000

/- CrowdSharp 2D Pareto Frontier Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: CrowdSharp.Pareto.pareto_pred (c1 c2 : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_point : pareto_pred (<x_exact>) (<y_exact>) := ... inside `namespace CrowdSharp.Pareto` (standard axioms only)
   Submit Proof:     POST /api/pareto/submit (JSON `slug`: `par-b65-sorting-n5-vs-n8`) -/



namespace CrowdSharp.Pareto

/-- 2D Pareto Frontier Specification: Comparison Sorting Decision-Tree Frontier: n = 5 (c₁) vs. n = 8 (c₂) -/
noncomputable def pareto_pred (c1 c2 : ℝ) : Prop :=
  (∀ k : ℕ, Nat.factorial 5 ≤ 2 ^ k → c1 ≤ (k : ℝ)) ∧
  (∀ k : ℕ, Nat.factorial 8 ≤ 2 ^ k → c2 ≤ (k : ℝ))

theorem target_point : pareto_pred (7) (16) := by
  constructor
  · intro k h
    have hk : 7 ≤ k := by
      by_contra! hk
      have hpow : 2^k ≤ (2:ℕ)^6 := pow_right_monotone (by decide) (by omega)
      have hh : Nat.factorial 5 ≤ (2:ℕ)^6 := h.trans hpow
      exact (by decide : ¬ Nat.factorial 5 ≤ (2:ℕ)^6) hh
    exact_mod_cast hk
  · intro k h
    have hk : 16 ≤ k := by
      by_contra! hk
      have hpow : 2^k ≤ (2:ℕ)^15 := pow_right_monotone (by decide) (by omega)
      exact (by decide : ¬ Nat.factorial 8 ≤ (2:ℕ)^15) (h.trans hpow)
    exact_mod_cast hk

end CrowdSharp.Pareto

set_option pp.fullNames true in
#print axioms CrowdSharp.Pareto.target_point
