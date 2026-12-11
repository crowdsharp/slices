/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lemmas/bridge-tatuzawa-l1-lower/ -/

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.NormNum

namespace CrowdSharp.Lemmas

/-- Positivity of Tatuzawa's effective lower bound factor 0.655 * ε / |D|^ε for ε > 0 and |D| ≥ 1. -/
def bridge_tatuzawa_factor_spec : Prop :=
  ∀ (ε D : ℝ), 0 < ε → 1 ≤ D →
    0 < (655 / 1000 : ℝ) * ε / (D ^ ε)

theorem target_lemma : bridge_tatuzawa_factor_spec := by
  intro ε D hε hD
  have hD' : 0 < D := zero_lt_one.trans_le hD
  exact div_pos (mul_pos (by norm_num) hε) (Real.rpow_pos_of_pos hD' _)

#print axioms target_lemma

end CrowdSharp.Lemmas
