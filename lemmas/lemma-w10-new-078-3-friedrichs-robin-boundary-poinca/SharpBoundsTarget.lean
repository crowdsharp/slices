import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.w10_new_078_3_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : w10_new_078_3_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w10-new-078-3-friedrichs-robin-boundary-poinca`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w10-new-078-3-friedrichs-robin-boundary-poinca/ (exclude .lake/) -/



open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w10-new-078-3-friedrichs-robin-boundary-poinca`) feeding `summit-w10-friedrichs-robin-boundary-poincare-n9` (Discrete Friedrichs–Robin Boundary Energy Inequality on 9-Element Mesh):
    Discrete Energy Difference-of-Squares Telescoping Lemma (Scale 13, Offset 21) -/
def w10_new_078_3_spec : Prop :=
  ∀ (N : ℕ) (u : ℕ → ℝ),
    (∑ j ∈ Finset.range N, (13 : ℝ) * (u (j + 1) - u j) * (u (j + 1) + u j + (42 : ℝ))) =
      (13 : ℝ) * ((u N) ^ 2 - (u 0) ^ 2 + (42 : ℝ) * (u N - u 0))

theorem target_lemma : w10_new_078_3_spec := by
  intro N u
  induction N with
  | zero => simp only [Finset.sum_range_zero, sub_self, mul_zero, add_zero]
  | succ N ih =>
      rw [Finset.sum_range_succ, ih]
      ring

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
