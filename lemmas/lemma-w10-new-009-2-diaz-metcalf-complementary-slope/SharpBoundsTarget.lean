/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.w10_new_009_2_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : w10_new_009_2_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w10-new-009-2-diaz-metcalf-complementary-slope`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w10-new-009-2-diaz-metcalf-complementary-slope/ (exclude .lake/) -/

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w10-new-009-2-diaz-metcalf-complementary-slope`) feeding `summit-w10-diaz-metcalf-complementary-slope-1-10` (Diaz–Metcalf All-n Complementary Bilinear Slope Inequality on Cone [1, 10]):
    Discrete Energy Difference-of-Squares Telescoping Lemma (Scale 10, Offset 16) -/
def w10_new_009_2_spec : Prop :=
  ∀ (N : ℕ) (u : ℕ → ℝ),
    (∑ j ∈ Finset.range N, (10 : ℝ) * (u (j + 1) - u j) * (u (j + 1) + u j + (32 : ℝ))) =
      (10 : ℝ) * ((u N) ^ 2 - (u 0) ^ 2 + (32 : ℝ) * (u N - u 0))

theorem target_lemma : w10_new_009_2_spec := by
  intro N u
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih]
    ring

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
