import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.w10_s0b_0120_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : w10_s0b_0120_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w10-s0b-0120-kelly-markowitz-risk-measures`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w10-s0b-0120-kelly-markowitz-risk-measures/ (exclude .lake/) -/



open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w10-s0b-0120-kelly-markowitz-risk-measures`) feeding `summit-kelly-markowitz-risk-measures` (Kelly Growth, Markowitz, Merton Portfolio & Risk Measures Summit):
    Discrete Energy Difference-of-Squares Telescoping Lemma (Scale 39, Offset 4) -/
def w10_s0b_0120_spec : Prop :=
  ∀ (N : ℕ) (u : ℕ → ℝ),
    (∑ j ∈ Finset.range N, (39 : ℝ) * (u (j + 1) - u j) * (u (j + 1) + u j + (8 : ℝ))) =
      (39 : ℝ) * ((u N) ^ 2 - (u 0) ^ 2 + (8 : ℝ) * (u N - u 0))

theorem target_lemma : w10_s0b_0120_spec := by
  intro N u
  let F (j : ℕ) : ℝ := (u j)^2 + 8 * u j
  calc
    _ = (39 : ℝ) * ∑ j ∈ Finset.range N, (F (j+1) - F j) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      dsimp only [F]
      ring
    _ = _ := by rw [Finset.sum_range_sub]; dsimp only [F]; ring

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
