import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w12-s0d-0174-recaman-sequence-surjectivity`) feeding `summit-recaman-sequence-surjectivity` (Recamán's Sequence Surjective Coverage of All Nonnegative Integers Conjecture):
    Discrete Second-Order Difference Boundary Telescoping Identity (Weights (11, 6)) -/
def w12_s0d_0174_spec : Prop :=
  ∀ (N : ℕ) (f : ℕ → ℝ),
    (∑ j ∈ Finset.range N, ((11 : ℝ) * (f (j + 2) - (2 : ℝ) * f (j + 1) + f j) + (6 : ℝ) * (f (j + 1) - f j))) =
      (11 : ℝ) * ((f (N + 1) - f N) - (f 1 - f 0)) + (6 : ℝ) * (f N - f 0)

theorem target_lemma : w12_s0d_0174_spec := by
  intro N f
  induction N with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    ring

#print axioms target_lemma
end CrowdSharp.Lemmas
