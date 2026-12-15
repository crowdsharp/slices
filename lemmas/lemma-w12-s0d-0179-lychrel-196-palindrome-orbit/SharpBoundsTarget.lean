/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.w12_s0d_0179_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : w12_s0d_0179_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w12-s0d-0179-lychrel-196-palindrome-orbit`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w12-s0d-0179-lychrel-196-palindrome-orbit/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w12-s0d-0179-lychrel-196-palindrome-orbit`) feeding `summit-lychrel-196-palindrome-orbit` (The 196 Problem: Eternal Base-10 Reverse-and-Add Palindrome Avoidance Conjecture):
    Discrete Second-Order Difference Boundary Telescoping Identity (Weights (16, 6)) -/
def w12_s0d_0179_spec : Prop :=
  ∀ (N : ℕ) (f : ℕ → ℝ),
    (∑ j ∈ Finset.range N, ((16 : ℝ) * (f (j + 2) - (2 : ℝ) * f (j + 1) + f j) + (6 : ℝ) * (f (j + 1) - f j))) =
      (16 : ℝ) * ((f (N + 1) - f N) - (f 1 - f 0)) + (6 : ℝ) * (f N - f 0)

theorem target_lemma : w12_s0d_0179_spec := by
  intro N f
  induction N with
  | zero => simp
  | succ N h =>
    rw [Finset.sum_range_succ, h]
    ring

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
