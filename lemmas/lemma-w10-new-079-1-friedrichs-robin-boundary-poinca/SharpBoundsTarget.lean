import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.w10_new_079_1_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : w10_new_079_1_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w10-new-079-1-friedrichs-robin-boundary-poinca`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w10-new-079-1-friedrichs-robin-boundary-poinca/ (exclude .lake/) -/



open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w10-new-079-1-friedrichs-robin-boundary-poinca`) feeding `summit-w10-friedrichs-robin-boundary-poincare-n10` (Discrete Friedrichs–Robin Boundary Energy Inequality on 10-Element Mesh):
    Discrete Energy Difference-of-Squares Telescoping Lemma (Scale 14, Offset 21) -/
def w10_new_079_1_spec : Prop :=
  ∀ (N : ℕ) (u : ℕ → ℝ),
    (∑ j ∈ Finset.range N, (14 : ℝ) * (u (j + 1) - u j) * (u (j + 1) + u j + (42 : ℝ))) =
      (14 : ℝ) * ((u N) ^ 2 - (u 0) ^ 2 + (42 : ℝ) * (u N - u 0))

theorem target_lemma : w10_new_079_1_spec := by
  intro N u
  let F (j : ℕ) : ℝ := (14 : ℝ) * ((u j)^2 + 42 * u j)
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
