import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith


open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w10-s0b-0017-lang-trotter-conjecture`) feeding `summit-lang-trotter-conjecture` (Lang–Trotter Conjecture (Frobenius Traces a_p(E) = t)):
    Weighted Mean-Square vs. Linear Sieve Sum Cauchy Deficit Lemma (Scale κ = 18, Shift m = 2) -/
def w10_s0b_0017_spec : Prop :=
  ∀ (n : ℕ) (a : Fin n → ℝ),
    (18 : ℝ) * (∑ i : Fin n, (a i + (2 : ℝ))) ^ 2 ≤
      (18 : ℝ) * (n : ℝ) * (∑ i : Fin n, (a i + (2 : ℝ)) ^ 2)

theorem target_lemma : w10_s0b_0017_spec := by
  intro n a
  have h : (∑ i : Fin n, (a i+2))^2 ≤ (n:ℝ)*(∑ i : Fin n, (a i+2)^2) := by
    simpa using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun _ : Fin n => (1:ℝ)) (fun i => a i+2)
  calc
    _ ≤ 18*((n:ℝ)*(∑ i : Fin n, (a i+2)^2)) := mul_le_mul_of_nonneg_left h (by norm_num)
    _ = _ := by rw [mul_assoc]

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
