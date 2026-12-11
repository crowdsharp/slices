import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum


open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w10-s0b-0016-cohen-lenstra-heuristics`) feeding `summit-cohen-lenstra-heuristics` (Cohen–Lenstra Heuristics & p-Torsion in Class Groups):
    Weighted Mean-Square vs. Linear Sieve Sum Cauchy Deficit Lemma (Scale κ = 17, Shift m = 2) -/
def w10_s0b_0016_spec : Prop :=
  ∀ (n : ℕ) (a : Fin n → ℝ),
    (17 : ℝ) * (∑ i : Fin n, (a i + (2 : ℝ))) ^ 2 ≤
      (17 : ℝ) * (n : ℝ) * (∑ i : Fin n, (a i + (2 : ℝ)) ^ 2)

theorem target_lemma : w10_s0b_0016_spec := by
  intro n a
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun i : Fin n => a i + 2) (fun _ : Fin n => (1 : ℝ))
  have h' : (∑ i : Fin n, (a i + 2)) ^ 2 ≤
      (∑ i : Fin n, (a i + 2) ^ 2) * (n : ℝ) := by simpa using h
  rw [mul_assoc, mul_comm (n : ℝ)]
  exact mul_le_mul_of_nonneg_left h' (by norm_num)

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
