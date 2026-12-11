/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lemmas/bridge-stride-trading-3d-minkowski/ -/

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.NormNum

namespace CrowdSharp.Lemmas

/-- Exact stride-trading exponent improvement: for 0 < r < 1, r^(3/4) > r, while r^(3/2) < r. -/
def bridge_stride_exponent_spec : Prop :=
  ∀ r : ℝ, 0 < r → r < 1 → r ^ ((3 : ℝ) / 2) < r

theorem target_lemma : bridge_stride_exponent_spec := by
  intro r hr hr'
  exact Real.rpow_lt_self_of_lt_one hr hr' (by norm_num)

#print axioms target_lemma

end CrowdSharp.Lemmas
