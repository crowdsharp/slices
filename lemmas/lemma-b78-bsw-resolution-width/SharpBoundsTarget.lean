/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.lemma_b78_bsw_resolution_width_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : lemma_b78_bsw_resolution_width_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-b78-bsw-resolution-width`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-b78-bsw-resolution-width/ (exclude .lake/) -/

import Mathlib.Analysis.Complex.Exponential

namespace CrowdSharp.Lemmas

/-- Ben-Sasson–Wigderson Resolution Size–Width Tradeoff: Unifies exponential Resolution lower bounds for PHP and Tseitin formulas. -/
noncomputable def lemma_b78_bsw_resolution_width_spec : Prop :=
  ∀ (w w₀ n : ℝ), 0 < n → w₀ ≤ w → 1 + (w - w₀) ^ 2 / (2 * n) ≤ Real.exp ((w - w₀) ^ 2 / (2 * n))

theorem target_lemma : lemma_b78_bsw_resolution_width_spec := by
  intro w w₀ n _ _
  rw [add_comm (1 : ℝ)]
  exact Real.add_one_le_exp ((w-w₀)^2 / (2*n))

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
