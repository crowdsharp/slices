import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring


open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w12-s0d-0609-montgomery-pair-correlation`) feeding `summit-montgomery-pair-correlation` (Montgomery's Pair Correlation & Simple Zeros of ζ(s)):
    Discrete Second-Order Difference Boundary Telescoping Identity (Weights (36, 16)) -/
def w12_s0d_0609_spec : Prop :=
  ∀ (N : ℕ) (f : ℕ → ℝ),
    (∑ j ∈ Finset.range N, ((36 : ℝ) * (f (j + 2) - (2 : ℝ) * f (j + 1) + f j) + (16 : ℝ) * (f (j + 1) - f j))) =
      (36 : ℝ) * ((f (N + 1) - f N) - (f 1 - f 0)) + (16 : ℝ) * (f N - f 0)

theorem target_lemma : w12_s0d_0609_spec := by
  intro N f
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih]
    ring

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
