/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.w10_s0b_1226_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : w10_s0b_1226_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w10-s0b-1226-w6-schur-degree3-inequality`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w10-s0b-1226-w6-schur-degree3-inequality/ (exclude .lake/) -/

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w10-s0b-1226-w6-schur-degree3-inequality`) feeding `summit-w6-schur-degree3-inequality` (Schur's Degree-3 Symmetric Inequality (a(a−b)(a−c) + b(b−c)(b−a) + c(c−a)(c−b) ≥ 0)):
    Discrete Energy Difference-of-Squares Telescoping Lemma (Scale 38, Offset 8) -/
def w10_s0b_1226_spec : Prop :=
  ∀ (N : ℕ) (u : ℕ → ℝ),
    (∑ j ∈ Finset.range N, (38 : ℝ) * (u (j + 1) - u j) * (u (j + 1) + u j + (16 : ℝ))) =
      (38 : ℝ) * ((u N) ^ 2 - (u 0) ^ 2 + (16 : ℝ) * (u N - u 0))

theorem target_lemma : w10_s0b_1226_spec := by
  intro N u
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih]
    ring

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
