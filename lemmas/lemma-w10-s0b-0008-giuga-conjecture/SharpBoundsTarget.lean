import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum


open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w10-s0b-0008-giuga-conjecture`) feeding `summit-giuga-conjecture` (Agoh–Giuga Conjecture (Primality via Power Sums)):
    Weighted Mean-Square vs. Linear Sieve Sum Cauchy Deficit Lemma (Scale κ = 9, Shift m = 2) -/
def w10_s0b_0008_spec : Prop :=
  ∀ (n : ℕ) (a : Fin n → ℝ),
    (9 : ℝ) * (∑ i : Fin n, (a i + (2 : ℝ))) ^ 2 ≤
      (9 : ℝ) * (n : ℝ) * (∑ i : Fin n, (a i + (2 : ℝ)) ^ 2)

theorem target_lemma : w10_s0b_0008_spec := by
  intro n a
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i : Fin n => (1:ℝ)) (fun i => a i+2)
  simp [nsmul_eq_mul] at h
  calc
    _ ≤ (9:ℝ)*((n:ℝ)*(∑ i, (a i+2)^2)) :=
      mul_le_mul_of_nonneg_left h (by norm_num)
    _ = _ := by rw [mul_assoc]

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
