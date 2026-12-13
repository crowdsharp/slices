import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.w10_s0b_0995_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : w10_s0b_0995_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w10-s0b-0995-w16-beta2-alt-mid`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w10-s0b-0995-w16-beta2-alt-mid/ (exclude .lake/) -/



open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w10-s0b-0995-w16-beta2-alt-mid`) feeding `summit-w16-beta2-alt-mid` (Dirichlet Beta β(2) Partial Sums Mid-Scale Envelope Summit):
    Discrete Energy Difference-of-Squares Telescoping Lemma (Scale 12, Offset 3) -/
def w10_s0b_0995_spec : Prop :=
  ∀ (N : ℕ) (u : ℕ → ℝ),
    (∑ j ∈ Finset.range N, (12 : ℝ) * (u (j + 1) - u j) * (u (j + 1) + u j + (6 : ℝ))) =
      (12 : ℝ) * ((u N) ^ 2 - (u 0) ^ 2 + (6 : ℝ) * (u N - u 0))

theorem target_lemma : w10_s0b_0995_spec := by
  intro N u
  let F (j : ℕ) : ℝ := (u j)^2 + 6 * u j
  calc
    _ = (12 : ℝ) * ∑ j ∈ Finset.range N, (F (j+1) - F j) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      dsimp only [F]
      ring
    _ = _ := by rw [Finset.sum_range_sub]; dsimp only [F]; ring

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
