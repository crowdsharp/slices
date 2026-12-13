import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.w10_new_135_3_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : w10_new_135_3_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w10-new-135-3-neural-tangent-feature-learning-`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w10-new-135-3-neural-tangent-feature-learning- (exclude .lake/) -/



open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w10-new-135-3-neural-tangent-feature-learning-`) feeding `summit-w10-neural-tangent-feature-learning-sample-frontier` (Spherical Harmonic & Barron-Space Shallow Network Approximation Constant Frontier):
    Discrete Energy Difference-of-Squares Telescoping Lemma (Scale 20, Offset 2) -/
def w10_new_135_3_spec : Prop :=
  ∀ (N : ℕ) (u : ℕ → ℝ),
    (∑ j ∈ Finset.range N, (20 : ℝ) * (u (j + 1) - u j) * (u (j + 1) + u j + (4 : ℝ))) =
      (20 : ℝ) * ((u N) ^ 2 - (u 0) ^ 2 + (4 : ℝ) * (u N - u 0))

theorem target_lemma : w10_new_135_3_spec := by
  intro N u
  let F (j : ℕ) : ℝ := (u j)^2 + 4 * u j
  calc
    _ = (20 : ℝ) * ∑ j ∈ Finset.range N, (F (j+1) - F j) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      dsimp only [F]
      ring
    _ = _ := by rw [Finset.sum_range_sub]; dsimp only [F]; ring

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
