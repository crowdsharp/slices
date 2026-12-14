/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.w10_s0b_1067_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : w10_s0b_1067_spec := ... inside `noncomputable section

namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w10-s0b-1067-sendov-critical-point-unit-disk`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w10-s0b-1067-sendov-critical-point-unit-disk/ (exclude .lake/) -/

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring
open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w10-s0b-1067-sendov-critical-point-unit-disk`) feeding `summit-sendov-critical-point-unit-disk` (Sendov's Complex Polynomial Critical-Point Unit-Disk Conjecture (min_{P'(w)=0} |w − a| ≤ 1)):
    Discrete Energy Difference-of-Squares Telescoping Lemma (Scale 2, Offset 5) -/
def w10_s0b_1067_spec : Prop :=
  ∀ (N : ℕ) (u : ℕ → ℝ),
    (∑ j ∈ Finset.range N, (2 : ℝ) * (u (j + 1) - u j) * (u (j + 1) + u j + (10 : ℝ))) =
      (2 : ℝ) * ((u N) ^ 2 - (u 0) ^ 2 + (10 : ℝ) * (u N - u 0))

theorem target_lemma : w10_s0b_1067_spec := by
  intro N u
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih]
    ring

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
