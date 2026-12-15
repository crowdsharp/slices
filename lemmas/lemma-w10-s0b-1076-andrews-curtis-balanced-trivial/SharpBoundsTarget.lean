/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.w10_s0b_1076_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : w10_s0b_1076_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w10-s0b-1076-andrews-curtis-balanced-trivial`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w10-s0b-1076-andrews-curtis-balanced-trivial/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w10-s0b-1076-andrews-curtis-balanced-trivial`) feeding `summit-andrews-curtis-balanced-trivial` (Andrews–Curtis Balanced Trivial Group Presentation Conjecture):
    Discrete Energy Difference-of-Squares Telescoping Lemma (Scale 11, Offset 5) -/
def w10_s0b_1076_spec : Prop :=
  ∀ (N : ℕ) (u : ℕ → ℝ),
    (∑ j ∈ Finset.range N, (11 : ℝ) * (u (j + 1) - u j) * (u (j + 1) + u j + (10 : ℝ))) =
      (11 : ℝ) * ((u N) ^ 2 - (u 0) ^ 2 + (10 : ℝ) * (u N - u 0))

theorem target_lemma : w10_s0b_1076_spec := by
  intro N u
  induction N with
  | zero => simp
  | succ N h =>
    rw [Finset.sum_range_succ, h]
    ring

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
