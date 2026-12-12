import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring


open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w11-s0c-0199-minkowski-pell-lll`) feeding `summit-minkowski-pell-lll` (Minkowski Geometry of Numbers, Pell Equations & 2D LLL):
    Discrete Abel Summation-by-Parts & Partial-Sum Telescoping Identity (Stride κ = 28, Base m = 6) -/
def w11_s0c_0199_spec : Prop :=
  ∀ (N : ℕ) (A B : ℕ → ℝ),
    (∑ j ∈ Finset.range N, ((28 : ℝ) * ((A (j + 1) - A j) * B (j + 1) + A j * (B (j + 1) - B j)) + (6 : ℝ) * (A (j + 1) - A j))) =
      (28 : ℝ) * (A N * B N - A 0 * B 0) + (6 : ℝ) * (A N - A 0)

theorem target_lemma : w11_s0c_0199_spec := by
  intro N A B
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih]
    ring

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
