import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.w10_new_102_1_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : w10_new_102_1_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w10-new-102-1-opial-fractional-sobolev-sharp-c`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w10-new-102-1-opial-fractional-sobolev-sharp-c/ (exclude .lake/) -/



open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w10-new-102-1-opial-fractional-sobolev-sharp-c`) feeding `summit-w10-opial-fractional-sobolev-sharp-constants-frontier` (Fractional & Higher-Order L^p Opial Inequality Best Constant Frontier):
    Discrete Energy Difference-of-Squares Telescoping Lemma (Scale 42, Offset 22) -/
def w10_new_102_1_spec : Prop :=
  ∀ (N : ℕ) (u : ℕ → ℝ),
    (∑ j ∈ Finset.range N, (42 : ℝ) * (u (j + 1) - u j) * (u (j + 1) + u j + (44 : ℝ))) =
      (42 : ℝ) * ((u N) ^ 2 - (u 0) ^ 2 + (44 : ℝ) * (u N - u 0))

theorem target_lemma : w10_new_102_1_spec := by
  intro N u
  let F (j : ℕ) : ℝ := (42 : ℝ) * ((u j)^2 + 44 * u j)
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
