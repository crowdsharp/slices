import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w10-s0b-1136-kalai-3d-centrally-symmetric-faces`) feeding `summit-kalai-3d-centrally-symmetric-faces` (Kalai's 3ᵈ Total Faces Conjecture for Centrally Symmetric Convex Polytopes):
    Discrete Energy Difference-of-Squares Telescoping Lemma (Scale 30, Offset 6) -/
def w10_s0b_1136_spec : Prop :=
  ∀ (N : ℕ) (u : ℕ → ℝ),
    (∑ j ∈ Finset.range N, (30 : ℝ) * (u (j + 1) - u j) * (u (j + 1) + u j + (12 : ℝ))) =
      (30 : ℝ) * ((u N) ^ 2 - (u 0) ^ 2 + (12 : ℝ) * (u N - u 0))

theorem target_lemma : w10_s0b_1136_spec := by
  intro N u
  induction N with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    ring

#print axioms target_lemma
end CrowdSharp.Lemmas
