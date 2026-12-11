/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.w12_s0d_0377_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : w12_s0d_0377_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w12-s0d-0377-w6-euler-four-square-identity`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w12-s0d-0377-w6-euler-four-square-identity/ (exclude .lake/) -/

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w12-s0d-0377-w6-euler-four-square-identity`) feeding `summit-w6-euler-four-square-identity` (Euler's Four-Square Multiplicative Identity (Norm Multiplicativity of Quaternions ℍ)):
    Discrete Second-Order Difference Boundary Telescoping Identity (Weights (9, 11)) -/
def w12_s0d_0377_spec : Prop :=
  ∀ (N : ℕ) (f : ℕ → ℝ),
    (∑ j ∈ Finset.range N, ((9 : ℝ) * (f (j + 2) - (2 : ℝ) * f (j + 1) + f j) + (11 : ℝ) * (f (j + 1) - f j))) =
      (9 : ℝ) * ((f (N + 1) - f N) - (f 1 - f 0)) + (11 : ℝ) * (f N - f 0)

theorem target_lemma : w12_s0d_0377_spec := by
  intro N f
  induction N with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    ring

#print axioms target_lemma

end CrowdSharp.Lemmas
