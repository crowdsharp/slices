/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.w10_s0b_1238_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : w10_s0b_1238_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w10-s0b-1238-w6-parallelogram-law-polarization`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w10-s0b-1238-w6-parallelogram-law-polarization/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Ring.Finset

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w10-s0b-1238-w6-parallelogram-law-polarization`) feeding `summit-w6-parallelogram-law-polarization` (Parallelogram Law & Polarization Identity (‖u + v‖² + ‖u − v‖² = 2 ‖u‖² + 2 ‖v‖²)):
    Discrete Energy Difference-of-Squares Telescoping Lemma (Scale 9, Offset 9) -/
def w10_s0b_1238_spec : Prop :=
  ∀ (N : ℕ) (u : ℕ → ℝ),
    (∑ j ∈ Finset.range N, (9 : ℝ) * (u (j + 1) - u j) * (u (j + 1) + u j + (18 : ℝ))) =
      (9 : ℝ) * ((u N) ^ 2 - (u 0) ^ 2 + (18 : ℝ) * (u N - u 0))

theorem target_lemma : w10_s0b_1238_spec := by
  intro n u
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih]; ring

#print axioms target_lemma

end CrowdSharp.Lemmas
