import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w12-s0d-0173-ulam-1-2-sequence-positive-density`) feeding `summit-ulam-1-2-sequence-positive-density` (Ulam's (1, 2)-Unique-Sum Sequence Positive Natural Density Conjecture):
    Discrete Second-Order Difference Boundary Telescoping Identity (Weights (10, 6)) -/
def w12_s0d_0173_spec : Prop :=
  ∀ (N : ℕ) (f : ℕ → ℝ),
    (∑ j ∈ Finset.range N, ((10 : ℝ) * (f (j + 2) - (2 : ℝ) * f (j + 1) + f j) + (6 : ℝ) * (f (j + 1) - f j))) =
      (10 : ℝ) * ((f (N + 1) - f N) - (f 1 - f 0)) + (6 : ℝ) * (f N - f 0)

theorem target_lemma : w12_s0d_0173_spec := by
  intro N f
  induction N with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    ring

#print axioms target_lemma
end CrowdSharp.Lemmas
