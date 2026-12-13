import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.NormNum

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w10-s0b-0256-w6-lagrange-four-square-summatory`) feeding `summit-w6-lagrange-four-square-summatory` (Four-Square Summatory R₄(N) = ∑_{n≤N} r₄(n) ~ (π²/2)N² Summit):
    Weighted Mean-Square vs. Linear Sieve Sum Cauchy Deficit Lemma (Scale κ = 11, Shift m = 8) -/
def w10_s0b_0256_spec : Prop :=
  ∀ (n : ℕ) (a : Fin n → ℝ),
    (11 : ℝ) * (∑ i : Fin n, (a i + (8 : ℝ))) ^ 2 ≤
      (11 : ℝ) * (n : ℝ) * (∑ i : Fin n, (a i + (8 : ℝ)) ^ 2)

end CrowdSharp.Lemmas

namespace CrowdSharp.Lemmas
theorem target_lemma : w10_s0b_0256_spec := by
  intro n a
  have h : (∑ i : Fin n, (a i+8))^2 ≤ (n : ℝ)*(∑ i : Fin n, (a i+8)^2) := by
    simpa [nsmul_eq_mul, mul_comm] using
      (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i : Fin n => a i+8) (fun _ => (1 : ℝ)))
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left h (by norm_num)
end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
