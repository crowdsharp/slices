import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith


open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w9-s0-0114-partitions-euler-ramanujan`) feeding `summit-partitions-euler-ramanujan` (Euler's Partition & Pentagonal Theorems, Ramanujan Congruences & HR Bounds):
    Weighted Degree-Square Cauchy–Turán Deficit Lemma (Part Count r = 4, Multiplier m = 5) -/
def w9_s0_0114_spec : Prop :=
  ∀ (n : ℕ) (d : Fin n → ℝ),
    (∑ i : Fin n, ((4 : ℝ) * d i + (5 : ℝ))) ^ 2 ≤
      (n : ℝ) * (∑ i : Fin n, ((4 : ℝ) * d i + (5 : ℝ)) ^ 2)

theorem target_lemma : w9_s0_0114_spec := by
  intro n d
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun i : Fin n => (4 : ℝ) * d i + 5) (fun _ : Fin n => (1 : ℝ))
  simpa [mul_comm] using h

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
