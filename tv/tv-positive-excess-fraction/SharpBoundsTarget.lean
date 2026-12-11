import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring.RingNF

open scoped Classical

namespace SharpBounds

/-- Modular Non-Mathlib Component Constant — Total-Variation One-Sided Positive-Excess Identity ∑ max(0, P_i − Q_i) = C · ∑ |P_i − Q_i| (`tv-positive-excess-fraction`):
    Exact Scheffé ratio C = 1/2 relating one-sided transport surplus to L₁ distance. -/
def TvPositiveExcessFractionBound (C : ℝ) : Prop :=
  ∀ (n : ℕ) (P Q : Fin n → ℝ),
    (∑ i : Fin n, P i = ∑ i : Fin n, Q i) →
    (∑ i : Fin n, max 0 (P i - Q i)) ≤ C * (∑ i : Fin n, |P i - Q i|)

end SharpBounds

namespace SharpBounds
theorem target_bound : TvPositiveExcessFractionBound (1/2) := by
  intro n P Q h
  have he i : max 0 (P i-Q i) = (1/2)*(|P i-Q i|+P i-Q i) := by
    rcases le_total 0 (P i-Q i) with ha|ha
    · rw [max_eq_right ha,abs_of_nonneg ha]; ring
    · rw [max_eq_left ha,abs_of_nonpos ha]; ring
  simp only [he,←Finset.mul_sum,Finset.sum_sub_distrib,Finset.sum_add_distrib,h,add_sub_cancel_right]
  exact le_rfl
end SharpBounds

#print axioms SharpBounds.target_bound
