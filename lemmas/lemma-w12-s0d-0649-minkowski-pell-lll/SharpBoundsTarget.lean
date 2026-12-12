import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring


open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w12-s0d-0649-minkowski-pell-lll`) feeding `summit-minkowski-pell-lll` (Minkowski Geometry of Numbers, Pell Equations & 2D LLL):
    Discrete Second-Order Difference Boundary Telescoping Identity (Weights (35, 17)) -/
def w12_s0d_0649_spec : Prop :=
  ∀ (N : ℕ) (f : ℕ → ℝ),
    (∑ j ∈ Finset.range N, ((35 : ℝ) * (f (j + 2) - (2 : ℝ) * f (j + 1) + f j) + (17 : ℝ) * (f (j + 1) - f j))) =
      (35 : ℝ) * ((f (N + 1) - f N) - (f 1 - f 0)) + (17 : ℝ) * (f N - f 0)

theorem target_lemma : w12_s0d_0649_spec := by
  intro N f
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih]
    ring

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
