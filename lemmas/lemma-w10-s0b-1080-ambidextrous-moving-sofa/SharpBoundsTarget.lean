import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w10-s0b-1080-ambidextrous-moving-sofa`) feeding `summit-ambidextrous-moving-sofa` (Conway–Romik Ambidextrous Moving Sofa Maximum-Area Problem):
    Discrete Energy Difference-of-Squares Telescoping Lemma (Scale 15, Offset 5) -/
def w10_s0b_1080_spec : Prop :=
  ∀ (N : ℕ) (u : ℕ → ℝ),
    (∑ j ∈ Finset.range N, (15 : ℝ) * (u (j + 1) - u j) * (u (j + 1) + u j + (10 : ℝ))) =
      (15 : ℝ) * ((u N) ^ 2 - (u 0) ^ 2 + (10 : ℝ) * (u N - u 0))

theorem target_lemma : w10_s0b_1080_spec := by
  intro N u
  induction N with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    ring

#print axioms target_lemma
end CrowdSharp.Lemmas
