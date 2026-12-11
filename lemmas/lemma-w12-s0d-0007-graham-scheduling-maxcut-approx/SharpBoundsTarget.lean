/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.w12_s0d_0007_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : w12_s0d_0007_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w12-s0d-0007-graham-scheduling-maxcut-approx`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w12-s0d-0007-graham-scheduling-maxcut-approx/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w12-s0d-0007-graham-scheduling-maxcut-approx`) feeding `summit-graham-scheduling-maxcut-approx` (Graham's (2 − 1/m) Parallel List-Scheduling & Weighted Max-Cut 1/2 Theorems):
    Exact Two-Branch Quadratic Jensen-Defect Variance Identity (Mixture (8/10, 2/10)) -/
def w12_s0d_0007_spec : Prop :=
  ∀ (n : ℕ) (u v : Fin n → ℝ),
    (∑ i : Fin n, (((8 : ℝ) / (10 : ℝ)) * (u i) ^ 2 + ((2 : ℝ) / (10 : ℝ)) * (v i) ^ 2 -
      (((8 : ℝ) / (10 : ℝ)) * u i + ((2 : ℝ) / (10 : ℝ)) * v i) ^ 2)) =
      ((16 : ℝ) / (100 : ℝ)) * (∑ i : Fin n, (u i - v i) ^ 2)

theorem target_lemma : w12_s0d_0007_spec := by
  intro n u v
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

#print axioms target_lemma

end CrowdSharp.Lemmas
