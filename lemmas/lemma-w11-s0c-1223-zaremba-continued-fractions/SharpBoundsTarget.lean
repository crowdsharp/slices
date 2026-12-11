/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.w11_s0c_1223_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : w11_s0c_1223_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w11-s0c-1223-zaremba-continued-fractions`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w11-s0c-1223-zaremba-continued-fractions/ (exclude .lake/) -/

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w11-s0c-1223-zaremba-continued-fractions`) feeding `summit-zaremba-continued-fractions` (Zaremba's Bounded Partial Quotients Conjecture (B = 5)):
    Discrete Abel Summation-by-Parts & Partial-Sum Telescoping Identity (Stride κ = 20, Base m = 30) -/
def w11_s0c_1223_spec : Prop :=
  ∀ (N : ℕ) (A B : ℕ → ℝ),
    (∑ j ∈ Finset.range N, ((20 : ℝ) * ((A (j + 1) - A j) * B (j + 1) + A j * (B (j + 1) - B j)) + (30 : ℝ) * (A (j + 1) - A j))) =
      (20 : ℝ) * (A N * B N - A 0 * B 0) + (30 : ℝ) * (A N - A 0)

theorem target_lemma : w11_s0c_1223_spec := by
  intro N
  induction N with
  | zero => simp
  | succ N ih =>
      intros
      rw [Finset.sum_range_succ, ih]
      ring

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
