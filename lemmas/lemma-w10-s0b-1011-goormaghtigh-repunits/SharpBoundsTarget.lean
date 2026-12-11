import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum


open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w10-s0b-1011-goormaghtigh-repunits`) feeding `summit-goormaghtigh-repunits` (Goormaghtigh's Exponential Repunit Equation):
    Weighted Mean-Square vs. Linear Sieve Sum Cauchy Deficit Lemma (Scale κ = 28, Shift m = 3) -/
def w10_s0b_1011_spec : Prop :=
  ∀ (n : ℕ) (a : Fin n → ℝ),
    (28 : ℝ) * (∑ i : Fin n, (a i + (3 : ℝ))) ^ 2 ≤
      (28 : ℝ) * (n : ℝ) * (∑ i : Fin n, (a i + (3 : ℝ)) ^ 2)

theorem target_lemma : w10_s0b_1011_spec := by
  intro n a
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun _ : Fin n => (1:ℝ)) (fun i => a i+3)
  simp at h
  calc
    _ ≤ 28*((n:ℝ)*(∑ i : Fin n, (a i+3)^2)) := mul_le_mul_of_nonneg_left h (by norm_num)
    _ = _ := by rw [mul_assoc]

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
