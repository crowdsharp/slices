/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.lemma_w8_nesbitt_cleared_sos_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : lemma_w8_nesbitt_cleared_sos_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w8-nesbitt-cleared-sos`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w8-nesbitt-cleared-sos/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Classical ∀n Capstone Lemma — Nesbitt Cleared-Denominator Sum-of-Squares Form (`lemma-w8-nesbitt-cleared-sos`):
    Certifies the exact non-negative polynomial identity obtained after clearing denominators in Nesbitt's inequality. -/
def lemma_w8_nesbitt_cleared_sos_spec : Prop :=
  ∀ (a b c : ℝ), 0 ≤ a → 0 ≤ b → 0 ≤ c →
    3 * (b + c) * (c + a) * (a + b) ≤
      2 * (a * (c + a) * (a + b) + b * (b + c) * (a + b) + c * (b + c) * (c + a))



theorem target_lemma : lemma_w8_nesbitt_cleared_sos_spec  := by
  intro a b c ha hb hc
  nlinarith only [mul_nonneg (add_nonneg ha hb) (sq_nonneg (a-b)),
    mul_nonneg (add_nonneg hb hc) (sq_nonneg (b-c)),
    mul_nonneg (add_nonneg hc ha) (sq_nonneg (c-a))]

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
