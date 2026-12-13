import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open scoped Classical

namespace SharpBounds

/-- Locked CrowdSharp Wave 10 Constant Specification (`w10-cournot-social-welfare-n18-gamma-1-4` — Mathematical Economics · Oligopoly Welfare Benchmarks):
    Cournot 18-Firm Quadratic-Cost Market Maximum Social Surplus (Cost Slope γ = 1/4).
    Exact Marshallian first-best social surplus n/(2(n+γ)) = 36/73 in an 18-firm industry with linear demand 1 − Q and convex cost (γ/2)q_i² at γ = 1/4. -/
def target_pred (C : ℝ) : Prop :=
  0 < C ∧ ∀ q : Fin 18 → ℝ,
    (∑ i : Fin 18, q i) - ((1 : ℝ) / 2) * (∑ i : Fin 18, q i) ^ 2 - ((1 : ℝ) / (8 : ℝ)) * (∑ i : Fin 18, (q i) ^ 2) ≤ C

end SharpBounds

namespace SharpBounds
theorem target_bound : target_pred (36/73 : ℝ) := by
  refine ⟨by norm_num, ?_⟩
  intro q
  have centered :
      (∑ i, (q i - (4/73 : ℝ))^2) =
        (∑ i, (q i)^2) - (2 * (4/73 : ℝ)) * (∑ i, q i) + (18 : ℝ) * (4/73 : ℝ)^2 := by
    calc
      _ = ∑ i, ((q i)^2 - (2 * (4/73 : ℝ)) * q i + (4/73 : ℝ)^2) := by
        apply Finset.sum_congr rfl
        intro i _
        ring
      _ = _ := by
        simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
          Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        norm_num
  have hlocal : 0 ≤ ∑ i, (q i - (4/73 : ℝ))^2 :=
    Finset.sum_nonneg fun i _ => sq_nonneg _
  rw [centered] at hlocal
  have htotal := sq_nonneg ((∑ i, q i) - (72/73 : ℝ))
  nlinarith only [hlocal, htotal]

theorem lower_bound_for_any_valid_constant (C : ℝ) (h : target_pred C) : (36/73 : ℝ) ≤ C := by
  have hv := h.2 (fun _ => (4/73 : ℝ))
  norm_num [Finset.sum_const, nsmul_eq_mul] at hv
  exact hv

end SharpBounds

#print axioms SharpBounds.target_bound
#print axioms SharpBounds.lower_bound_for_any_valid_constant
