import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.NormNum

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w10-s0b-0719-w16-shifted-harm-m2-asymp`) feeding `summit-w16-shifted-harm-m2-asymp` (Shifted Harmonic Tail Σ 1/(k+2) Asymptotic Horizon Summit):
    Weighted Mean-Square vs. Linear Sieve Sum Cauchy Deficit Lemma (Scale κ = 23, Shift m = 19) -/
def w10_s0b_0719_spec : Prop :=
  ∀ (n : ℕ) (a : Fin n → ℝ),
    (23 : ℝ) * (∑ i : Fin n, (a i + (19 : ℝ))) ^ 2 ≤
      (23 : ℝ) * (n : ℝ) * (∑ i : Fin n, (a i + (19 : ℝ)) ^ 2)

end CrowdSharp.Lemmas

namespace CrowdSharp.Lemmas


/-- Stage 0 Structural Lemma (`lemma-w10-s0b-0007-lehmer-totient-problem`) feeding `summit-lehmer-totient-problem` (Lehmer's Totient Problem (φ(n) | n − 1 ⇒ n Prime?)):
    Weighted Mean-Square vs. Linear Sieve Sum Cauchy Deficit Lemma (Scale κ = 23, Shift m = 19) -/
def w10_s0b_0007_spec : Prop :=
  ∀ (n : ℕ) (a : Fin n → ℝ),
    (23 : ℝ) * (∑ i : Fin n, (a i + (19 : ℝ))) ^ 19 ≤
      (23 : ℝ) * (n : ℝ) * (∑ i : Fin n, (a i + (19 : ℝ)) ^ 19)

theorem target_lemma : w10_s0b_0719_spec := by
  intro n a
  let f (i : Fin n) : ℝ := a i + 19
  have h : (∑ i, f i)^2 ≤ (n : ℝ) * (∑ i, (f i)^2) := by
    simpa [nsmul_eq_mul, mul_comm] using
      (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ f (fun _ => (1 : ℝ)))
  change (23 : ℝ) * (∑ i, f i)^2 ≤ (23 : ℝ) * (n : ℝ) * (∑ i, (f i)^2)
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left h (by norm_num)


end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
