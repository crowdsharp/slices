/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lemmas/spec_lemma_lll_d1_shearer_quarter_threshold/ -/

import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Degree-1 Lovász Local Lemma Sharp Quarter Threshold (max_{x ∈ [0,1)} x(1 − x) = 1/4) (`lemma-lll-d1-shearer-quarter-threshold`): For dependency degree d = 1, the asymmetric LLL condition p ≤ x(1 − x) is satisfiable up to p = 1/4 at x = 1/2 (sharper than 1/(2e) ≈ 0.1839). -/
def lemma_lll_d1_shearer_quarter_threshold_spec : Prop :=
  ∀ p : ℝ, 0 ≤ p →
    (p ≤ (1 / 4 : ℝ) ↔ ∃ x : ℝ, 0 ≤ x ∧ x ≤ 1 ∧ p ≤ x * (1 - x))

theorem target_lemma : lemma_lll_d1_shearer_quarter_threshold_spec := by
  intro p _
  constructor
  · intro hp
    exact ⟨1/2, by norm_num, by norm_num, by linarith⟩
  · rintro ⟨x, _, _, hx⟩
    nlinarith [sq_nonneg (x - 1/2)]

#print axioms target_lemma

end CrowdSharp.Lemmas
