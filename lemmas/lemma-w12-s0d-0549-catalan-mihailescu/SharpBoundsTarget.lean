/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.w12_s0d_0549_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : w12_s0d_0549_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w12-s0d-0549-catalan-mihailescu`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w12-s0d-0549-catalan-mihailescu/ (exclude .lake/) -/

import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w12-s0d-0549-catalan-mihailescu`) feeding `summit-catalan-mihailescu` (Catalan's Conjecture (Mihăilescu's Theorem) in Lean 4):
    Discrete Second-Order Difference Boundary Telescoping Identity (Weights (17, 15)) -/
def w12_s0d_0549_spec : Prop :=
  ∀ (N : ℕ) (f : ℕ → ℝ),
    (∑ j ∈ Finset.range N, ((17 : ℝ) * (f (j + 2) - (2 : ℝ) * f (j + 1) + f j) + (15 : ℝ) * (f (j + 1) - f j))) =
      (17 : ℝ) * ((f (N + 1) - f N) - (f 1 - f 0)) + (15 : ℝ) * (f N - f 0)

theorem target_lemma : w12_s0d_0549_spec := by
  intro N f
  induction N with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    ring

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
