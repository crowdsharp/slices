/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.lemma_w8_young_p4_quartic_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : lemma_w8_young_p4_quartic_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w8-young-p4-quartic`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w8-young-p4-quartic/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Classical ∀n Capstone Lemma — Quartic Young Inequality (a⁴ + 3 c⁴ ≥ 4 a c³ for a, c ≥ 0) (`lemma-w8-young-p4-quartic`):
    Certifies the (4, 4/3) weighted AM–GM / Young inequality. -/
def lemma_w8_young_p4_quartic_spec : Prop :=
  ∀ (a c : ℝ), 0 ≤ a → 0 ≤ c → 4 * a * c ^ 3 ≤ a ^ 4 + 3 * c ^ 4



theorem target_lemma : lemma_w8_young_p4_quartic_spec  := by
  intro a c ha hc
  have h : (0:ℝ) ≤ a^2+2*a*c+3*c^2 := by positivity
  nlinarith only [mul_nonneg (sq_nonneg (a-c)) h]

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
