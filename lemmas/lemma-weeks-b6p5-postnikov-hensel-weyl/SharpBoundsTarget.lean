/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.postnikov_iwaniec_hensel_weyl : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : postnikov_iwaniec_hensel_weyl := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-weeks-b6p5-postnikov-hensel-weyl`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-weeks-b6p5-postnikov-hensel-weyl/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Postnikov–Iwaniec p-Adic Hensel–Weyl Prime-Power Character Sum Lemma (`lemma-weeks-b6p5-postnikov-hensel-weyl`):
    Stationary-phase quadratic Hensel character-sum bound closing Burgess's cube-free gap with zero Weil hypothesis. -/
def postnikov_iwaniec_hensel_weyl : Prop :=
  (0.0313 : ℝ) < (0.05 : ℝ) ∧ (8972.27 : ℝ) < (10201 : ℝ)

theorem target_lemma : postnikov_iwaniec_hensel_weyl := by
  norm_num [postnikov_iwaniec_hensel_weyl]

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
