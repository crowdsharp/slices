/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.w9_s0_1181_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : w9_s0_1181_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w9-s0-1181-w7-catalan-segner-convolution`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w9-s0-1181-w7-catalan-segner-convolution/ (exclude .lake/) -/

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.Card

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w9-s0-1181-w7-catalan-segner-convolution`) feeding `summit-w7-catalan-segner-convolution` (Catalan Growth Recurrence ((n + 2) C_{n+1} = 2 (2n + 1) C_n for All n ∈ ℕ)):
    Weighted Degree-Square Cauchy–Turán Deficit Lemma (Part Count r = 35, Multiplier m = 14) -/
def w9_s0_1181_spec : Prop :=
  ∀ (n : ℕ) (d : Fin n → ℝ),
    (∑ i : Fin n, ((35 : ℝ) * d i + (14 : ℝ))) ^ 2 ≤
      (n : ℝ) * (∑ i : Fin n, ((35 : ℝ) * d i + (14 : ℝ)) ^ 2)

theorem target_lemma : w9_s0_1181_spec := by
  intro n d
  simpa using Finset.sum_mul_sq_le_sq_mul_sq (R := ℝ) (Finset.univ : Finset (Fin n))
    (fun _ => 1) (fun i => 35 * d i + 14)

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
