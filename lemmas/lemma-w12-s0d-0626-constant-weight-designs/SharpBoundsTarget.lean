import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring


open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w12-s0d-0626-constant-weight-designs`) feeding `summit-constant-weight-designs` (Constant-Weight Codes & Steiner Systems A(n, d, w)):
    Exact Two-Branch Quadratic Jensen-Defect Variance Identity (Mixture (12/29, 17/29)) -/
def w12_s0d_0626_spec : Prop :=
  ∀ (n : ℕ) (u v : Fin n → ℝ),
    (∑ i : Fin n, (((12 : ℝ) / (29 : ℝ)) * (u i) ^ 2 + ((17 : ℝ) / (29 : ℝ)) * (v i) ^ 2 -
      (((12 : ℝ) / (29 : ℝ)) * u i + ((17 : ℝ) / (29 : ℝ)) * v i) ^ 2)) =
      ((204 : ℝ) / (841 : ℝ)) * (∑ i : Fin n, (u i - v i) ^ 2)

theorem target_lemma : w12_s0d_0626_spec := by
  intro n u v
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  ring

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
