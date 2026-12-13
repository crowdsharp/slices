import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.NormNum

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w10-s0b-0084-sidon-golomb-roth-schur`) feeding `summit-sidon-golomb-roth-schur` (Sidon Sets, Golomb Rulers, Roth 3-AP & Schur Partitions Summit):
    Weighted Mean-Square vs. Linear Sieve Sum Cauchy Deficit Lemma (Scale κ = 3, Shift m = 4) -/
def w10_s0b_0084_spec : Prop :=
  ∀ (n : ℕ) (a : Fin n → ℝ),
    (3 : ℝ) * (∑ i : Fin n, (a i + (4 : ℝ))) ^ 2 ≤
      (3 : ℝ) * (n : ℝ) * (∑ i : Fin n, (a i + (4 : ℝ)) ^ 2)

end CrowdSharp.Lemmas

namespace CrowdSharp.Lemmas
theorem target_lemma : w10_s0b_0084_spec := by
  intro n a
  have h : (∑ i : Fin n, (a i+4))^2 ≤ (n : ℝ)*(∑ i : Fin n, (a i+4)^2) := by
    simpa [nsmul_eq_mul, mul_comm] using
      (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i : Fin n => a i+4) (fun _ => (1 : ℝ)))
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left h (by norm_num)
end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
