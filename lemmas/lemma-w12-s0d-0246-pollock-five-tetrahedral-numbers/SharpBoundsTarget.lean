import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w12-s0d-0246-pollock-five-tetrahedral-numbers`) feeding `summit-pollock-five-tetrahedral-numbers` (Pollock's Five-Tetrahedral-Numbers Conjecture (Every n ∈ ℕ Is a Sum of ≤ 5 Tetrahedral Numbers)):
    Discrete Second-Order Difference Boundary Telescoping Identity (Weights (42, 7)) -/
def w12_s0d_0246_spec : Prop :=
  ∀ (N : ℕ) (f : ℕ → ℝ),
    (∑ j ∈ Finset.range N, ((42 : ℝ) * (f (j + 2) - (2 : ℝ) * f (j + 1) + f j) + (7 : ℝ) * (f (j + 1) - f j))) =
      (42 : ℝ) * ((f (N + 1) - f N) - (f 1 - f 0)) + (7 : ℝ) * (f N - f 0)

theorem target_lemma : w12_s0d_0246_spec := by
  intro N f
  induction N with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    ring

#print axioms target_lemma
end CrowdSharp.Lemmas
