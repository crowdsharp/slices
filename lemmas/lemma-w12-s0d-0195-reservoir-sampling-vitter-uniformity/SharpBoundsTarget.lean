/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.w12_s0d_0195_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : w12_s0d_0195_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w12-s0d-0195-reservoir-sampling-vitter-uniformity`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w12-s0d-0195-reservoir-sampling-vitter-uniformity/ (exclude .lake/) -/

import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w12-s0d-0195-reservoir-sampling-vitter-uniformity`) feeding `summit-reservoir-sampling-vitter-uniformity` (Vitter's Algorithm R Streaming Reservoir Sampling Exact Uniformity & O(k(1 + ln(N/k))) Replacement Cost):
    Exact Two-Branch Quadratic Jensen-Defect Variance Identity (Mixture (32/38, 6/38)) -/
def w12_s0d_0195_spec : Prop :=
  ∀ (n : ℕ) (u v : Fin n → ℝ),
    (∑ i : Fin n, (((32 : ℝ) / (38 : ℝ)) * (u i) ^ 2 + ((6 : ℝ) / (38 : ℝ)) * (v i) ^ 2 -
      (((32 : ℝ) / (38 : ℝ)) * u i + ((6 : ℝ) / (38 : ℝ)) * v i) ^ 2)) =
      ((192 : ℝ) / (1444 : ℝ)) * (∑ i : Fin n, (u i - v i) ^ 2)

theorem target_lemma : w12_s0d_0195_spec := by
  intro n u v
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

#print axioms target_lemma

end CrowdSharp.Lemmas
