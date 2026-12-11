import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith


open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w10-s0b-1008-erdos-turan-additive-bases`) feeding `summit-erdos-turan-additive-bases` (Erdős–Turán Conjecture on Order-2 Additive Bases (Erdős #28)):
    Weighted Mean-Square vs. Linear Sieve Sum Cauchy Deficit Lemma (Scale κ = 25, Shift m = 3) -/
def w10_s0b_1008_spec : Prop :=
  ∀ (n : ℕ) (a : Fin n → ℝ),
    (25 : ℝ) * (∑ i : Fin n, (a i + (3 : ℝ))) ^ 2 ≤
      (25 : ℝ) * (n : ℝ) * (∑ i : Fin n, (a i + (3 : ℝ)) ^ 2)

theorem target_lemma : w10_s0b_1008_spec := by
  intro n a
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Fin n => (1:ℝ)) (fun i => a i+3)
  simp at h
  calc
    _ ≤ 25*((n:ℝ)*(∑ i : Fin n, (a i+3)^2)) := mul_le_mul_of_nonneg_left h (by norm_num)
    _ = _ := by rw [mul_assoc]

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
