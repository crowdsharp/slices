import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring


open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w12-s0d-0627-shannon-capacity-cycles`) feeding `summit-shannon-capacity-cycles` (Shannon Capacity of Odd Cycles: Θ(C₅) = √5 & Θ(C₇)):
    Exact Two-Branch Quadratic Jensen-Defect Variance Identity (Mixture (13/30, 17/30)) -/
def w12_s0d_0627_spec : Prop :=
  ∀ (n : ℕ) (u v : Fin n → ℝ),
    (∑ i : Fin n, (((13 : ℝ) / (30 : ℝ)) * (u i) ^ 2 + ((17 : ℝ) / (30 : ℝ)) * (v i) ^ 2 -
      (((13 : ℝ) / (30 : ℝ)) * u i + ((17 : ℝ) / (30 : ℝ)) * v i) ^ 2)) =
      ((221 : ℝ) / (900 : ℝ)) * (∑ i : Fin n, (u i - v i) ^ 2)

theorem target_lemma : w12_s0d_0627_spec := by
  intro n u v
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  ring

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
