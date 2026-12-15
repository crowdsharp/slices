import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.NormNum

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w10-s0b-0655-w16-sum-sigma1-mid`) feeding `summit-w16-sum-sigma1-mid` (Summatory Divisor Power Σ σ_1(k) Mid-Scale Envelope Summit):
    Weighted Mean-Square vs. Linear Sieve Sum Cauchy Deficit Lemma (Scale κ = 41, Shift m = 17) -/
def w10_s0b_0655_spec : Prop :=
  ∀ (n : ℕ) (a : Fin n → ℝ),
    (41 : ℝ) * (∑ i : Fin n, (a i + (17 : ℝ))) ^ 2 ≤
      (41 : ℝ) * (n : ℝ) * (∑ i : Fin n, (a i + (17 : ℝ)) ^ 2)

end CrowdSharp.Lemmas

namespace CrowdSharp.Lemmas
theorem target_lemma : w10_s0b_0655_spec := by
  intro n a
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ => (1 : ℝ)) (fun i => a i + 17)
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one] at h
  simpa only [← mul_assoc] using mul_le_mul_of_nonneg_left h (by norm_num : 0 ≤ (41 : ℝ))
end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
