import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open scoped Classical

namespace SharpBounds

/-- Locked CrowdSharp Wave 9 Constant Specification (`w9-polyak-gradient-contraction-6-29` — Optimization · Smooth Strongly Convex Rates):
    Polyak–Nesterov Optimal Gradient-Step Squared Contraction Factor for (μ=6, L=29).
    Exact dimension-free squared contraction factor ((L−μ)/(L+μ))² = 529/1225 at optimal step η* = 2/(μ+L) = 2/35 for (6, 29)-smooth strongly convex gradients, strictly improving the short-step η = 1/L rate (1 − μ/L)² = 529/841. -/
def target_pred (C : ℝ) : Prop :=
  0 < C ∧ ∀ (d : ℕ) (u v : Fin d → ℝ),
    (174 : ℝ) * (∑ i : Fin d, (u i) ^ 2) + (∑ i : Fin d, (v i) ^ 2) ≤ (35 : ℝ) * (∑ i : Fin d, u i * v i) →
    (∑ i : Fin d, (u i - ((2 : ℝ) / (35 : ℝ)) * v i) ^ 2) ≤ C * (∑ i : Fin d, (u i) ^ 2)

end SharpBounds

namespace SharpBounds
theorem target_bound : target_pred (529/1225 : ℝ) := by
  refine ⟨by norm_num, ?_⟩
  intro d u v hco
  have hexpansion :
      (∑ i, (u i - (2/35 : ℝ) * v i)^2) =
        (∑ i, (u i)^2) - (4/35 : ℝ) * (∑ i, u i*v i) + (4/1225 : ℝ) * (∑ i, (v i)^2) := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [hexpansion]
  linarith only [hco]

theorem lower_bound_for_any_valid_constant (C : ℝ) (hc : target_pred C) : (529/1225 : ℝ) ≤ C := by
  have hw := hc.2 1 (fun _ => (1 : ℝ)) (fun _ => (6 : ℝ)) (by norm_num [Fin.sum_univ_one])
  norm_num [Fin.sum_univ_one] at hw
  exact hw

end SharpBounds

#print axioms SharpBounds.target_bound
#print axioms SharpBounds.lower_bound_for_any_valid_constant
