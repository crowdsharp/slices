import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

set_option maxHeartbeats 400000

/- CrowdSharp 2D Pareto Frontier Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: CrowdSharp.Pareto.pareto_pred (kap_l tr_c : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_point : pareto_pred (<x_exact>) (<y_exact>) := ... inside `namespace CrowdSharp.Pareto` (standard axioms only)
   Submit Proof:     POST /api/pareto/submit (JSON `slug`: `pareto-w11-dual-robin-midpoint-trace-m15-kr4`) -/



namespace CrowdSharp.Pareto

/-- 2D Pareto Frontier (`pareto-w11-dual-robin-midpoint-trace-m15-kr4`): Left Robin stiffness `kap_l` (minimize boundary penalty)
    vs. midpoint trace constant `tr_c` (minimize) on `[0, 30]` with right stiffness `4`. -/
def pareto_pred (kap_l tr_c : ℝ) : Prop :=
  0 < kap_l ∧ 0 < tr_c ∧ ∀ u : ℕ → ℝ,
    (u 15) ^ 2 ≤ tr_c * (kap_l * (u 0) ^ 2 + (4 : ℝ) * (u 30) ^ 2 + (∑ j ∈ Finset.range 30, (u (j + 1) - u j) ^ 2))

theorem target_point : pareto_pred (1) (976/125) := by
  refine ⟨by norm_num, by norm_num, ?_⟩
  intro u
  let d (j : ℕ) : ℝ := u (j+1) - u j
  have hL := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range 15) (fun _ : ℕ => (1 : ℝ)) d
  simp only [d, one_mul, one_pow, Finset.sum_range_sub, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul, mul_one, Nat.cast_ofNat] at hL
  have hLeft : (u 15)^2 ≤ (16 : ℝ)*((u 0)^2 + ∑ j ∈ Finset.range 15, (d j)^2) := by
    dsimp only [d]
    nlinarith only [hL, sq_nonneg (u 15 - (16 : ℝ)*u 0)]
  have hR := Finset.sum_mul_sq_le_sq_mul_sq (Finset.Ico 15 30) (fun _ : ℕ => (1 : ℝ)) d
  simp only [d, one_mul, one_pow, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul,
    mul_one, Nat.reduceSub, Nat.cast_ofNat] at hR
  rw [Finset.sum_Ico_sub u (by decide : 15 ≤ 30)] at hR
  have hRight : (u 15)^2 ≤ (61/4 : ℝ)*((4 : ℝ)*(u 30)^2 + ∑ j ∈ Finset.Ico 15 30, (d j)^2) := by
    dsimp only [d]
    nlinarith only [hR, sq_nonneg (u 15 - (61 : ℝ)*u 30)]
  change (u 15)^2 ≤ (976/125 : ℝ)*(1*(u 0)^2 + 4*(u 30)^2 + ∑ j ∈ Finset.range 30, (d j)^2)
  rw [← Finset.sum_range_add_sum_Ico (fun j => (d j)^2) (by decide : 15 ≤ 30)]
  nlinarith only [hLeft, hRight]

end CrowdSharp.Pareto

set_option pp.fullNames true in
#print axioms CrowdSharp.Pareto.target_point
