import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

set_option maxHeartbeats 400000

/- CrowdSharp 2D Pareto Frontier Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: CrowdSharp.Pareto.pareto_pred (kap tr_c : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_point : pareto_pred (<x_exact>) (<y_exact>) := ... inside `namespace CrowdSharp.Pareto` (standard axioms only)
   Submit Proof:     POST /api/pareto/submit (JSON `slug`: `pareto-w10-robin-stiffness-vs-trace-n20-w3`) -/



namespace CrowdSharp.Pareto

/-- 2D Pareto Frontier (`pareto-w10-robin-stiffness-vs-trace-n20-w3`): Robin boundary spring stiffness `kap` vs. discrete H¹ trace constant `tr_c`
    on an `20`-element mesh with interior diffusivity `3`. -/
def pareto_pred (kap tr_c : ℝ) : Prop :=
  0 < kap ∧ 0 < tr_c ∧ ∀ u : ℕ → ℝ,
    (u 20) ^ 2 ≤ tr_c * (kap * (u 0) ^ 2 + (3 : ℝ) * (∑ j ∈ Finset.range 20, (u (j + 1) - u j) ^ 2))

theorem target_point : pareto_pred (1) (23/3) := by
  refine ⟨by norm_num, by norm_num, ?_⟩
  intro u
  have hc := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range 20)
    (fun _ : ℕ => (1 : ℝ)) (fun j => u (j+1)-u j)
  simp only [one_mul, one_pow, Finset.sum_range_sub, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul, mul_one, Nat.cast_ofNat] at hc
  nlinarith only [hc, sq_nonneg (u 20-(23/3 : ℝ)*u 0)]

end CrowdSharp.Pareto

set_option pp.fullNames true in
#print axioms CrowdSharp.Pareto.target_point
