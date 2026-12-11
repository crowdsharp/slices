/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lemmas/bridge-matiyasevich-dprm-diophantine/ -/

import Mathlib.Data.Int.Basic
import Mathlib.Tactic.Ring

namespace CrowdSharp.Lemmas

/-- Pell-equation recurrence core of Matiyasevich's exponential Diophantine coding: x² - (a² - 1) y² = 1 preserves solutions. -/
def bridge_pell_coding_step_spec : Prop :=
  ∀ (a x y : ℤ), x ^ 2 - (a ^ 2 - 1) * y ^ 2 = 1 →
    (a * x + (a ^ 2 - 1) * y) ^ 2 - (a ^ 2 - 1) * (x + a * y) ^ 2 = 1

theorem target_lemma : bridge_pell_coding_step_spec := by
  intro a x y h
  calc
    (a * x + (a ^ 2 - 1) * y) ^ 2 - (a ^ 2 - 1) * (x + a * y) ^ 2 =
        x ^ 2 - (a ^ 2 - 1) * y ^ 2 := by ring
    _ = 1 := h

#print axioms target_lemma

end CrowdSharp.Lemmas
