/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.w12_s0d_0383_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : w12_s0d_0383_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w12-s0d-0383-w6-galileo-odd-sum-squares`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w12-s0d-0383-w6-galileo-odd-sum-squares/ (exclude .lake/) -/

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w12-s0d-0383-w6-galileo-odd-sum-squares`) feeding `summit-w6-galileo-odd-sum-squares` (Galileo's Law of Odd Numbers (∑_{k=0}^{n−1} (2k + 1) = n² for All n ∈ ℕ)):
    Discrete Second-Order Difference Boundary Telescoping Identity (Weights (15, 11)) -/
def w12_s0d_0383_spec : Prop :=
  ∀ (N : ℕ) (f : ℕ → ℝ),
    (∑ j ∈ Finset.range N, ((15 : ℝ) * (f (j + 2) - (2 : ℝ) * f (j + 1) + f j) + (11 : ℝ) * (f (j + 1) - f j))) =
      (15 : ℝ) * ((f (N + 1) - f N) - (f 1 - f 0)) + (11 : ℝ) * (f N - f 0)

theorem target_lemma : w12_s0d_0383_spec := by
  intro N f
  induction N with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    ring

#print axioms target_lemma

end CrowdSharp.Lemmas
