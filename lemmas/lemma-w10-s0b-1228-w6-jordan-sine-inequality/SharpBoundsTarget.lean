/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.w10_s0b_1228_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : w10_s0b_1228_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w10-s0b-1228-w6-jordan-sine-inequality`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w10-s0b-1228-w6-jordan-sine-inequality/ (exclude .lake/) -/

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w10-s0b-1228-w6-jordan-sine-inequality`) feeding `summit-w6-jordan-sine-inequality` (Jordan's Sine Inequality ((2/π) x ≤ sin x ≤ x for All x ∈ [0, π/2])):
    Discrete Energy Difference-of-Squares Telescoping Lemma (Scale 40, Offset 8) -/
def w10_s0b_1228_spec : Prop :=
  ∀ (N : ℕ) (u : ℕ → ℝ),
    (∑ j ∈ Finset.range N, (40 : ℝ) * (u (j + 1) - u j) * (u (j + 1) + u j + (16 : ℝ))) =
      (40 : ℝ) * ((u N) ^ 2 - (u 0) ^ 2 + (16 : ℝ) * (u N - u 0))

theorem target_lemma : w10_s0b_1228_spec := by
  intro N u
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih]
    ring

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
