import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w10-s0b-0671-w16-hurwitz-4-3-sq-asymp`) feeding `summit-w16-hurwitz-4-3-sq-asymp` (Hurwitz ζ(2, 3/4) Partial Sums Asymptotic Horizon Summit):
    Weighted Mean-Square vs. Linear Sieve Sum Cauchy Deficit Lemma (Scale κ = 16, Shift m = 18) -/
def w10_s0b_0671_spec : Prop :=
  ∀ (n : ℕ) (a : Fin n → ℝ),
    (16 : ℝ) * (∑ i : Fin n, (a i + (18 : ℝ))) ^ 2 ≤
      (16 : ℝ) * (n : ℝ) * (∑ i : Fin n, (a i + (18 : ℝ)) ^ 2)

end CrowdSharp.Lemmas

namespace CrowdSharp.Lemmas
theorem target_lemma : w10_s0b_0671_spec := by
  intro n a
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun i : Fin n => a i + (18 : ℝ)) (fun _ => (1 : ℝ))
  simp at h
  calc
    (16 : ℝ) * (∑ i : Fin n, (a i + 18)) ^ 2 ≤ 16 * ((∑ i : Fin n, (a i + 18) ^ 2) * (n : ℝ)) :=
      mul_le_mul_of_nonneg_left h (by norm_num)
    _ = 16 * (n : ℝ) * (∑ i : Fin n, (a i + 18) ^ 2) := by ring
end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
