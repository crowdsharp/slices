import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Positivity

set_option maxHeartbeats 400000

/- CrowdSharp 2D Pareto Frontier Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: CrowdSharp.Pareto.pareto_pred (alpha c_fl : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_point : pareto_pred (<x_exact>) (<y_exact>) := ... inside `namespace CrowdSharp.Pareto` (standard axioms only)
   Submit Proof:     POST /api/pareto/submit (JSON `slug`: `pareto-w11-mixture-divergence-weight-vs-floor-b68`) -/



namespace CrowdSharp.Pareto

/-- 2D Pareto Frontier (`pareto-w11-mixture-divergence-weight-vs-floor-b68`): Mixture weight `alpha` (higher relaxes denominator regularity)
    vs. guaranteed squared-TV lower multiplier `c_fl` (higher is sharper Pinsker-type floor) at β = `68`. -/
def pareto_pred (alpha c_fl : ℝ) : Prop :=
  0 < alpha ∧ 0 < c_fl ∧ ∀ (n : ℕ) (p q : Fin n → ℝ),
    (∀ i : Fin n, 0 < p i ∧ 0 < q i) → (∑ i : Fin n, p i) = 1 → (∑ i : Fin n, q i) = 1 →
    c_fl * (∑ i : Fin n, |p i - q i|) ^ 2 ≤ (∑ i : Fin n, (p i - q i) ^ 2 / (alpha * p i + (68 : ℝ) * q i))

theorem target_point : pareto_pred (1) (1/69) := by
  refine ⟨by norm_num, by norm_num, ?_⟩
  intro n p q h hp hq
  let w (i : Fin n) : ℝ := 1*p i + 68*q i
  have hw (i : Fin n) (_ : i ∈ Finset.univ) : 0 < w i := by
    obtain ⟨hpi, hqi⟩ := h i
    dsimp only [w]
    positivity
  have hmass : (∑ i, w i) = (69 : ℝ) := by
    simp only [w, Finset.sum_add_distrib, ← Finset.mul_sum, hp, hq]
    norm_num
  have hc := Finset.sq_sum_div_le_sum_sq_div Finset.univ
    (fun i => |p i - q i|) hw
  rw [hmass, div_eq_mul_one_div, mul_comm] at hc
  simpa only [w, sq_abs] using hc

end CrowdSharp.Pareto

set_option pp.fullNames true in
#print axioms CrowdSharp.Pareto.target_point
