/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.w10_s0b_1243_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : w10_s0b_1243_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w10-s0b-1243-w6-geometric-series-partial-sum`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w10-s0b-1243-w6-geometric-series-partial-sum/ (exclude .lake/) -/

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w10-s0b-1243-w6-geometric-series-partial-sum`) feeding `summit-w6-geometric-series-partial-sum` (Finite Geometric Series Identity ((1 − r) ∑_{k=0}^n r^k = 1 − r^{n+1} for All n ∈ ℕ, r ∈ ℝ)):
    Discrete Energy Difference-of-Squares Telescoping Lemma (Scale 14, Offset 9) -/
def w10_s0b_1243_spec : Prop :=
  ∀ (N : ℕ) (u : ℕ → ℝ),
    (∑ j ∈ Finset.range N, (14 : ℝ) * (u (j + 1) - u j) * (u (j + 1) + u j + (18 : ℝ))) =
      (14 : ℝ) * ((u N) ^ 2 - (u 0) ^ 2 + (18 : ℝ) * (u N - u 0))

theorem target_lemma : w10_s0b_1243_spec := by
  intro N u
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih]
    ring

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
