/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.w10_s0b_1240_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : w10_s0b_1240_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w10-s0b-1240-w6-mengoli-telescoping-reciprocal`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w10-s0b-1240-w6-mengoli-telescoping-reciprocal/ (exclude .lake/) -/

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w10-s0b-1240-w6-mengoli-telescoping-reciprocal`) feeding `summit-w6-mengoli-telescoping-reciprocal` (Mengoli's Telescoping Reciprocal Series (∑_{k=1}^n 1/(k(k+1)) = n / (n + 1) < 1)):
    Discrete Energy Difference-of-Squares Telescoping Lemma (Scale 11, Offset 9) -/
def w10_s0b_1240_spec : Prop :=
  ∀ (N : ℕ) (u : ℕ → ℝ),
    (∑ j ∈ Finset.range N, (11 : ℝ) * (u (j + 1) - u j) * (u (j + 1) + u j + (18 : ℝ))) =
      (11 : ℝ) * ((u N) ^ 2 - (u 0) ^ 2 + (18 : ℝ) * (u N - u 0))

theorem target_lemma : w10_s0b_1240_spec := by
  intro N u
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih]
    ring

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
