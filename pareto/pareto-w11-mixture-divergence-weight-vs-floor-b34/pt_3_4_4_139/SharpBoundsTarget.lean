import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace CrowdSharp.Pareto

/-- 2D Pareto Frontier (`pareto-w11-mixture-divergence-weight-vs-floor-b34`): Mixture weight `alpha` (higher relaxes denominator regularity)
    vs. guaranteed squared-TV lower multiplier `c_fl` (higher is sharper Pinsker-type floor) at β = `34`. -/
def pareto_pred (alpha c_fl : ℝ) : Prop :=
  0 < alpha ∧ 0 < c_fl ∧ ∀ (n : ℕ) (p q : Fin n → ℝ),
    (∀ i : Fin n, 0 < p i ∧ 0 < q i) → (∑ i : Fin n, p i) = 1 → (∑ i : Fin n, q i) = 1 →
    c_fl * (∑ i : Fin n, |p i - q i|) ^ 2 ≤ (∑ i : Fin n, (p i - q i) ^ 2 / (alpha * p i + (34 : ℝ) * q i))

end CrowdSharp.Pareto

namespace CrowdSharp.Pareto
theorem target_point : pareto_pred (3/4) (4/139) := by
  refine ⟨by norm_num, by norm_num, ?_⟩
  intro n p q h hp hq
  let g (i : Fin n) := (3/4 : ℝ) * p i + (34 : ℝ) * q i
  have hg : ∀ i ∈ (Finset.univ : Finset (Fin n)), 0 < g i := by
    intro i _
    obtain ⟨hp, hq⟩ := h i
    dsimp [g]
    positivity
  have hc := Finset.sq_sum_div_le_sum_sq_div Finset.univ (fun i => |p i - q i|) hg
  have hsum : (∑ i, g i) = (139/4 : ℝ) := by
    simp only [g, Finset.sum_add_distrib, ← Finset.mul_sum, hp, hq, mul_one]
    norm_num
  rw [hsum] at hc
  simp only [sq_abs] at hc
  calc
    _ = (∑ i, |p i-q i|)^2 / (139/4 : ℝ) := by ring
    _ ≤ _ := hc

theorem upper_bound_for_any_valid_floor (C : ℝ) (h : pareto_pred (3/4) C) : C ≤ (4/139 : ℝ) := by
  let p : Fin 2 → ℝ := ![207/278, 71/278]
  let q : Fin 2 → ℝ := ![275/556, 281/556]
  have hh := h.2.2 2 p q (by intro i; fin_cases i <;> norm_num [p,q])
    (by norm_num [p,Fin.sum_univ_two]) (by norm_num [q,Fin.sum_univ_two])
  norm_num [p,q,Fin.sum_univ_two] at hh
  linarith only [hh]

end CrowdSharp.Pareto

#print axioms CrowdSharp.Pareto.target_point
#print axioms CrowdSharp.Pareto.upper_bound_for_any_valid_floor
