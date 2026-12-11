/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.w12_s0d_0595_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : w12_s0d_0595_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w12-s0d-0595-erdos-discrepancy`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w12-s0d-0595-erdos-discrepancy/ (exclude .lake/) -/

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w12-s0d-0595-erdos-discrepancy`) feeding `summit-erdos-discrepancy` (Erdős Discrepancy Problem (Tao 2015) & Quantitative Bounds):
    Discrete Second-Order Difference Boundary Telescoping Identity (Weights (22, 16)) -/
def w12_s0d_0595_spec : Prop :=
  ∀ (N : ℕ) (f : ℕ → ℝ),
    (∑ j ∈ Finset.range N, ((22 : ℝ) * (f (j + 2) - (2 : ℝ) * f (j + 1) + f j) + (16 : ℝ) * (f (j + 1) - f j))) =
      (22 : ℝ) * ((f (N + 1) - f N) - (f 1 - f 0)) + (16 : ℝ) * (f N - f 0)

theorem target_lemma : w12_s0d_0595_spec := by
  intro N
  induction N with
  | zero => simp
  | succ N ih =>
      intros
      rw [Finset.sum_range_succ, ih]
      ring

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
