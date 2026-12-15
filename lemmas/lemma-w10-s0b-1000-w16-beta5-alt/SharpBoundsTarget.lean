import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.w10_s0b_1000_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : w10_s0b_1000_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w10-s0b-1000-w16-beta5-alt`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w10-s0b-1000-w16-beta5-alt/ (exclude .lake/) -/



open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w10-s0b-1000-w16-beta5-alt`) feeding `summit-w16-beta5-alt` (Dirichlet Beta β(5) Partial Sums Upper Bracket Summit):
    Discrete Energy Difference-of-Squares Telescoping Lemma (Scale 17, Offset 3) -/
def w10_s0b_1000_spec : Prop :=
  ∀ (N : ℕ) (u : ℕ → ℝ),
    (∑ j ∈ Finset.range N, (17 : ℝ) * (u (j + 1) - u j) * (u (j + 1) + u j + (6 : ℝ))) =
      (17 : ℝ) * ((u N) ^ 2 - (u 0) ^ 2 + (6 : ℝ) * (u N - u 0))

theorem target_lemma : w10_s0b_1000_spec := by
  intro N u
  let F (j : ℕ) : ℝ := (17 : ℝ) * ((u j)^2 + 6 * u j)
  calc
    _ = ∑ j ∈ Finset.range N, (F (j+1) - F j) := by
      apply Finset.sum_congr rfl
      intro j _
      dsimp only [F]
      ring
    _ = _ := by
      rw [Finset.sum_range_sub]
      dsimp only [F]
      ring

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
