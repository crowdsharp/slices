/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.w9_s0_0197_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : w9_s0_0197_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w9-s0-0197-w1-ramsey-cages-moore-bounds`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w9-s0-0197-w1-ramsey-cages-moore-bounds/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w9-s0-0197-w1-ramsey-cages-moore-bounds`) feeding `summit-w1-ramsey-cages-moore-bounds` (Moore Cage Bounds, High-Girth Graphs & Planar Edge Limits Summit):
    Weighted Degree-Square Cauchy–Turán Deficit Lemma (Part Count r = 13, Multiplier m = 7) -/
def w9_s0_0197_spec : Prop :=
  ∀ (n : ℕ) (d : Fin n → ℝ),
    (∑ i : Fin n, ((13 : ℝ) * d i + (7 : ℝ))) ^ 2 ≤
      (n : ℝ) * (∑ i : Fin n, ((13 : ℝ) * d i + (7 : ℝ)) ^ 2)

theorem target_lemma : w9_s0_0197_spec := by
  intro n d
  let x (i : Fin n) := (13 : ℝ) * d i + 7
  simpa [x,mul_comm] using
    (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Fin n => (1 : ℝ)) x)

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
