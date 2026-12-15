import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

set_option maxHeartbeats 400000

/- CrowdSharp 2D Pareto Frontier Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: CrowdSharp.Pareto.pareto_pred (kap_l tr_c : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_point : pareto_pred (<x_exact>) (<y_exact>) := ... inside `namespace CrowdSharp.Pareto` (standard axioms only)
   Submit Proof:     POST /api/pareto/submit (JSON `slug`: `pareto-w11-dual-robin-midpoint-trace-m15-kr1`) -/



namespace CrowdSharp.Pareto

/-- 2D Pareto Frontier (`pareto-w11-dual-robin-midpoint-trace-m15-kr1`): Left Robin stiffness `kap_l` (minimize boundary penalty)
    vs. midpoint trace constant `tr_c` (minimize) on `[0, 30]` with right stiffness `1`. -/
def pareto_pred (kap_l tr_c : ℝ) : Prop :=
  0 < kap_l ∧ 0 < tr_c ∧ ∀ u : ℕ → ℝ,
    (u 15) ^ 2 ≤ tr_c * (kap_l * (u 0) ^ 2 + (1 : ℝ) * (u 30) ^ 2 + (∑ j ∈ Finset.range 30, (u (j + 1) - u j) ^ 2))

theorem target_point : pareto_pred (1) (8) := by
  refine ⟨by norm_num, by norm_num, ?_⟩
  intro u
  let d (j : ℕ) : ℝ := u (j + 1) - u j
  let z : ℝ := u 15
  have side (e : ℝ) (v : ℕ → ℝ)
      (hv : (∑ j ∈ Finset.range 15, v j) = z - e) :
      z^2 ≤ (16 : ℝ) * (1*e^2 + ∑ j ∈ Finset.range 15, (v j)^2) := by
    have hs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range 15) (fun _ => (1 : ℝ)) v
    simp only [one_mul, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one, hv] at hs
    have hscaled := mul_le_mul_of_nonneg_left hs (by norm_num : (0 : ℝ) ≤ 16/15)
    nlinarith only [hscaled, sq_nonneg ((16 : ℝ) * e - z)]
  have hl := side (u 0) d (Finset.sum_range_sub u 15)
  have hrSum : (∑ j ∈ Finset.range 15, -d (15+j)) = z - u 30 := by
    rw [Finset.sum_neg_distrib]
    change -(∑ j ∈ Finset.range 15, ((fun j => u (15+j)) (j+1) - (fun j => u (15+j)) j)) = _
    rw [Finset.sum_range_sub (fun j => u (15+j)) 15]
    change -(u 30 - z) = z - u 30
    exact neg_sub _ _
  have hr := side (u 30) (fun j => -d (15+j)) hrSum
  simp only [neg_sq] at hr
  change z^2 ≤ (8 : ℝ) * (1*u 0^2 + 1*u 30^2 + ∑ j ∈ Finset.range (15+15), (d j)^2)
  rw [Finset.sum_range_add]
  linarith only [hl, hr]

end CrowdSharp.Pareto

set_option pp.fullNames true in
#print axioms CrowdSharp.Pareto.target_point
