/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.w11_s0c_0103_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : w11_s0c_0103_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w11-s0c-0103-catalan-mihailescu`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w11-s0c-0103-catalan-mihailescu/ (exclude .lake/) -/

import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w11-s0c-0103-catalan-mihailescu`) feeding `summit-catalan-mihailescu` (Catalan's Conjecture (Mihăilescu's Theorem) in Lean 4):
    Discrete Abel Summation-by-Parts & Partial-Sum Telescoping Identity (Stride κ = 18, Base m = 4) -/
def w11_s0c_0103_spec : Prop :=
  ∀ (N : ℕ) (A B : ℕ → ℝ),
    (∑ j ∈ Finset.range N, ((18 : ℝ) * ((A (j + 1) - A j) * B (j + 1) + A j * (B (j + 1) - B j)) + (4 : ℝ) * (A (j + 1) - A j))) =
      (18 : ℝ) * (A N * B N - A 0 * B 0) + (4 : ℝ) * (A N - A 0)

theorem target_lemma : w11_s0c_0103_spec := by
  intro N A B
  induction N with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    ring

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
