/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.w11_s0c_0061_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : w11_s0c_0061_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w11-s0c-0061-w8-faulhaber-sum-of-fourth-powers`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w11-s0c-0061-w8-faulhaber-sum-of-fourth-powers/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Ring.Finset

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w11-s0c-0061-w8-faulhaber-sum-of-fourth-powers`) feeding `summit-w8-faulhaber-sum-of-fourth-powers` (Faulhaber's Fourth-Power Summation Identity (30 ∑_{k=0}^n k⁴ = n(n+1)(2n+1)(3n²+3n−1))):
    Discrete Abel Summation-by-Parts & Partial-Sum Telescoping Identity (Stride κ = 19, Base m = 3) -/
def w11_s0c_0061_spec : Prop :=
  ∀ (N : ℕ) (A B : ℕ → ℝ),
    (∑ j ∈ Finset.range N, ((19 : ℝ) * ((A (j + 1) - A j) * B (j + 1) + A j * (B (j + 1) - B j)) + (3 : ℝ) * (A (j + 1) - A j))) =
      (19 : ℝ) * (A N * B N - A 0 * B 0) + (3 : ℝ) * (A N - A 0)

theorem target_lemma : w11_s0c_0061_spec := by
  intro N A B
  induction N with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih]; ring

#print axioms target_lemma

end CrowdSharp.Lemmas
