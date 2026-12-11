/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.w10_s0b_1235_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : w10_s0b_1235_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w10-s0b-1235-w6-qm-am-all-n`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w10-s0b-1235-w6-qm-am-all-n/ (exclude .lake/) -/

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w10-s0b-1235-w6-qm-am-all-n`) feeding `summit-w6-qm-am-all-n` (Quadratic-Mean ≥ Arithmetic-Mean Inequality ((∑_{i=1}^n x_i)² ≤ n ∑_{i=1}^n x_i² for All n ∈ ℕ)):
    Discrete Energy Difference-of-Squares Telescoping Lemma (Scale 6, Offset 9) -/
def w10_s0b_1235_spec : Prop :=
  ∀ (N : ℕ) (u : ℕ → ℝ),
    (∑ j ∈ Finset.range N, (6 : ℝ) * (u (j + 1) - u j) * (u (j + 1) + u j + (18 : ℝ))) =
      (6 : ℝ) * ((u N) ^ 2 - (u 0) ^ 2 + (18 : ℝ) * (u N - u 0))

theorem target_lemma : w10_s0b_1235_spec := by
  intro N u
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih]
    ring

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
