import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

open scoped Classical

namespace SharpBounds

/-- Locked CrowdSharp Wave 10 Constant Specification (`w10-monotone-resolvent-contraction-idx6-6-1` — Convex Analysis · Monotone Operator Resolvents):
    Minty–Rockafellar Strongly Monotone Resolvent Squared Contraction at γμ = 6.
    Exact squared contraction factor 1/(1+γμ)² = 1/49 of the proximal resolvent J_{γA} = (I+γA)⁻¹ at γμ = 6, strictly improving the naive 1/(1+2γμ) = 1/13 drop-the-square bound via Cauchy–Schwarz. -/
def target_pred (C : ℝ) : Prop :=
  0 < C ∧ ∀ (d : ℕ) (a b : Fin d → ℝ),
    (6 : ℝ) * (∑ i : Fin d, (a i) ^ 2) ≤ (∑ i : Fin d, a i * b i) →
    (∑ i : Fin d, (a i) ^ 2) ≤ C * (∑ i : Fin d, (a i + b i) ^ 2)

end SharpBounds

namespace SharpBounds
theorem target_bound : target_pred (1/49 : ℝ) := by
  refine ⟨by norm_num, ?_⟩
  intro d a b hmono
  have hterm (i : Fin d) :
      (-35 : ℝ) * (a i)^2 + (14 : ℝ) * (a i * b i) ≤ (a i + b i)^2 := by
    nlinarith only [sq_nonneg (b i - (6 : ℝ) * a i)]
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hterm i)
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
  have hmono' := mul_le_mul_of_nonneg_left hmono (by norm_num : 0 ≤ (14 : ℝ))
  nlinarith only [hsum, hmono']

theorem lower_bound_for_any_valid_constant (C : ℝ) (h : target_pred C) : (1/49 : ℝ) ≤ C := by
  have hw := h.2 1 (fun _ => (1 : ℝ)) (fun _ => (6 : ℝ)) (by norm_num [Fin.sum_univ_one])
  norm_num [Fin.sum_univ_one] at hw
  linarith only [hw]

end SharpBounds

#print axioms SharpBounds.target_bound
#print axioms SharpBounds.lower_bound_for_any_valid_constant
