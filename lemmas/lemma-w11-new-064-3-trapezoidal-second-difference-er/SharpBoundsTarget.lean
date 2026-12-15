import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Ring

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w11-new-064-3-trapezoidal-second-difference-er`) feeding `summit-w11-trapezoidal-second-difference-error-n6` (Discrete Trapezoidal Second-Difference Peano Remainder Theorem on 6 Panels):
    Discrete Abel Summation-by-Parts & Partial-Sum Telescoping Identity (Stride κ = 30, Base m = 14) -/
def w11_new_064_3_spec : Prop :=
  ∀ (N : ℕ) (A B : ℕ → ℝ),
    (∑ j ∈ Finset.range N, ((30 : ℝ) * ((A (j + 1) - A j) * B (j + 1) + A j * (B (j + 1) - B j)) + (14 : ℝ) * (A (j + 1) - A j))) =
      (30 : ℝ) * (A N * B N - A 0 * B 0) + (14 : ℝ) * (A N - A 0)

end CrowdSharp.Lemmas

namespace CrowdSharp.Lemmas
theorem target_lemma : w11_new_064_3_spec := by
  intro N A B
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih]
    ring
end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
