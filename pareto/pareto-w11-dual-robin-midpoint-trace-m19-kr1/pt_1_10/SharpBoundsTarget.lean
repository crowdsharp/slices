import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

set_option maxHeartbeats 400000

/- CrowdSharp 2D Pareto Frontier Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: CrowdSharp.Pareto.pareto_pred (kap_l tr_c : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_point : pareto_pred (<x_exact>) (<y_exact>) := ... inside `namespace CrowdSharp.Pareto` (standard axioms only)
   Submit Proof:     POST /api/pareto/submit (JSON `slug`: `pareto-w11-dual-robin-midpoint-trace-m19-kr1`) -/



namespace CrowdSharp.Pareto

/-- 2D Pareto Frontier (`pareto-w11-dual-robin-midpoint-trace-m19-kr1`): Left Robin stiffness `kap_l` (minimize boundary penalty)
    vs. midpoint trace constant `tr_c` (minimize) on `[0, 38]` with right stiffness `1`. -/
def pareto_pred (kap_l tr_c : ℝ) : Prop :=
  0 < kap_l ∧ 0 < tr_c ∧ ∀ u : ℕ → ℝ,
    (u 19) ^ 2 ≤ tr_c * (kap_l * (u 0) ^ 2 + (1 : ℝ) * (u 38) ^ 2 + (∑ j ∈ Finset.range 38, (u (j + 1) - u j) ^ 2))

theorem target_point : pareto_pred (1) (10) := by
  refine ⟨by norm_num, by norm_num, ?_⟩
  intro u
  let d (j : ℕ) : ℝ := u (j + 1) - u j
  let z : ℝ := u 19
  have side (e : ℝ) (v : ℕ → ℝ)
      (hv : (∑ j ∈ Finset.range 19, v j) = z - e) :
      z^2 ≤ (20 : ℝ) * (1*e^2 + ∑ j ∈ Finset.range 19, (v j)^2) := by
    have hs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range 19) (fun _ => (1 : ℝ)) v
    simp only [one_mul, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one, hv] at hs
    have hscaled := mul_le_mul_of_nonneg_left hs (by norm_num : (0 : ℝ) ≤ 20/19)
    nlinarith only [hscaled, sq_nonneg ((20 : ℝ) * e - z)]
  have hl := side (u 0) d (Finset.sum_range_sub u 19)
  have hrSum : (∑ j ∈ Finset.range 19, -d (19+j)) = z - u 38 := by
    rw [Finset.sum_neg_distrib]
    change -(∑ j ∈ Finset.range 19, ((fun j => u (19+j)) (j+1) - (fun j => u (19+j)) j)) = _
    rw [Finset.sum_range_sub (fun j => u (19+j)) 19]
    change -(u 38 - z) = z - u 38
    exact neg_sub _ _
  have hr := side (u 38) (fun j => -d (19+j)) hrSum
  simp only [neg_sq] at hr
  change z^2 ≤ (10 : ℝ) * (1*u 0^2 + 1*u 38^2 + ∑ j ∈ Finset.range (19+19), (d j)^2)
  rw [Finset.sum_range_add]
  linarith only [hl, hr]

end CrowdSharp.Pareto

set_option pp.fullNames true in
#print axioms CrowdSharp.Pareto.target_point
