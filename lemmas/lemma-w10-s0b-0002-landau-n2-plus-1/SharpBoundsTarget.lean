import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum


open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w10-s0b-0002-landau-n2-plus-1`) feeding `summit-landau-n2-plus-1` (Landau's n^2 + 1 Primes & Squarefree Polynomials):
    Weighted Mean-Square vs. Linear Sieve Sum Cauchy Deficit Lemma (Scale κ = 3, Shift m = 2) -/
def w10_s0b_0002_spec : Prop :=
  ∀ (n : ℕ) (a : Fin n → ℝ),
    (3 : ℝ) * (∑ i : Fin n, (a i + (2 : ℝ))) ^ 2 ≤
      (3 : ℝ) * (n : ℝ) * (∑ i : Fin n, (a i + (2 : ℝ)) ^ 2)

theorem target_lemma : w10_s0b_0002_spec := by
  intro n a
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun _ : Fin n => (1:ℝ)) (fun i => a i+2)
  simp at h
  calc
    _ ≤ 3*((n:ℝ)*(∑ i : Fin n, (a i+2)^2)) := mul_le_mul_of_nonneg_left h (by norm_num)
    _ = _ := by rw [mul_assoc]

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
