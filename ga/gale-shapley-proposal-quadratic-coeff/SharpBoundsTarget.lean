import Mathlib.Data.Fintype.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic

open scoped Classical

namespace SharpBounds

/-- Modular Non-Mathlib Component Constant — Gale–Shapley Worst-Case Proposal Quadratic Coefficient (∑_i props_i ≤ C · n²) (`gale-shapley-proposal-quadratic-coeff`):
    Exact sharp universal quadratic coefficient C = 1 bounding total Gale-Shapley proposals n^2 - n + 1 <= C * n^2 for all n >= 1. -/
def GaleShapleyProposalQuadraticCoeffBound (C : ℝ) : Prop :=
  ∀ (n : ℕ) (props : Fin n → ℕ) (i_last : Fin n),
    1 ≤ n →
    props i_last ≤ n →
    (∀ i : Fin n, i ≠ i_last → props i ≤ n - 1) →
    ((∑ i : Fin n, props i : ℕ) : ℝ) ≤ C * ((n : ℝ) ^ 2)

end SharpBounds

namespace SharpBounds
theorem target_bound : GaleShapleyProposalQuadraticCoeffBound (1) := by
  intro n p j hn hj h
  have hsum : (∑ i,p i) ≤ n^2 := by
    have bound := Finset.sum_le_sum (s:=Finset.univ) (g:=fun _ => n) (fun i _ => (show p i≤n by
      by_cases he : i=j
      · simpa [he] using hj
      · exact (h i he).trans (Nat.sub_le _ _)))
    simpa [pow_two] using bound
  rw [one_mul]
  exact_mod_cast hsum
end SharpBounds

#print axioms SharpBounds.target_bound
