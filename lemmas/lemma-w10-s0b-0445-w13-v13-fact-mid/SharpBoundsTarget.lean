import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.NormNum

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w10-s0b-0445-w13-v13-fact-mid`) feeding `summit-w13-v13-fact-mid` (13-Adic Valuations v_13(n!) Mid-Scale Envelope Summit):
    Weighted Mean-Square vs. Linear Sieve Sum Cauchy Deficit Lemma (Scale κ = 36, Shift m = 12) -/
def w10_s0b_0445_spec : Prop :=
  ∀ (n : ℕ) (a : Fin n → ℝ),
    (36 : ℝ) * (∑ i : Fin n, (a i + (12 : ℝ))) ^ 2 ≤
      (36 : ℝ) * (n : ℝ) * (∑ i : Fin n, (a i + (12 : ℝ)) ^ 2)

end CrowdSharp.Lemmas

namespace CrowdSharp.Lemmas
theorem target_lemma : w10_s0b_0445_spec := by
  intro n a
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ => (1 : ℝ)) (fun i => a i + 12)
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one] at h
  simpa only [← mul_assoc] using mul_le_mul_of_nonneg_left h (by norm_num : 0 ≤ (36 : ℝ))
end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
