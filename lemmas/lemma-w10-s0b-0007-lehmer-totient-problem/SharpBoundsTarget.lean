import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum


open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w10-s0b-0007-lehmer-totient-problem`) feeding `summit-lehmer-totient-problem` (Lehmer's Totient Problem (φ(n) | n − 1 ⇒ n Prime?)):
    Weighted Mean-Square vs. Linear Sieve Sum Cauchy Deficit Lemma (Scale κ = 8, Shift m = 2) -/
def w10_s0b_0007_spec : Prop :=
  ∀ (n : ℕ) (a : Fin n → ℝ),
    (8 : ℝ) * (∑ i : Fin n, (a i + (2 : ℝ))) ^ 2 ≤
      (8 : ℝ) * (n : ℝ) * (∑ i : Fin n, (a i + (2 : ℝ)) ^ 2)

theorem target_lemma : w10_s0b_0007_spec := by
  intro n a
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i : Fin n => (1:ℝ)) (fun i => a i+2)
  simp [nsmul_eq_mul] at h
  calc
    _ ≤ (8:ℝ)*((n:ℝ)*(∑ i, (a i+2)^2)) :=
      mul_le_mul_of_nonneg_left h (by norm_num)
    _ = _ := by rw [mul_assoc]

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
