import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w10-s0b-0635-w16-jordan-j7-asymp`) feeding `summit-w16-jordan-j7-asymp` (Jordan Totient J_7(n) Asymptotic Horizon Summit):
    Weighted Mean-Square vs. Linear Sieve Sum Cauchy Deficit Lemma (Scale κ = 21, Shift m = 17) -/
def w10_s0b_0635_spec : Prop :=
  ∀ (n : ℕ) (a : Fin n → ℝ),
    (21 : ℝ) * (∑ i : Fin n, (a i + (17 : ℝ))) ^ 2 ≤
      (21 : ℝ) * (n : ℝ) * (∑ i : Fin n, (a i + (17 : ℝ)) ^ 2)

end CrowdSharp.Lemmas

namespace CrowdSharp.Lemmas
theorem target_lemma : w10_s0b_0635_spec := by
  intro n a
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Fin n => (1 : ℝ)) (fun i => a i + 17)
  simp at h
  linarith only [h]
end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
