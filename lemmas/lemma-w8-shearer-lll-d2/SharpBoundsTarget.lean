import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.lemma_w8_shearer_lll_d2_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : lemma_w8_shearer_lll_d2_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w8-shearer-lll-d2`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w8-shearer-lll-d2/ (exclude .lake/) -/



namespace CrowdSharp.Lemmas

/-- Shearer LLL Degree-2 Exact Value p_c(2) = 1/4. -/
noncomputable def lemma_w8_shearer_lll_d2_spec : Prop :=
  (((2 - 1) ^ (2 - 1) : ℕ) : ℝ) / ((2 ^ 2 : ℕ) : ℝ) = 1 / 4

theorem target_lemma : lemma_w8_shearer_lll_d2_spec := by
  unfold lemma_w8_shearer_lll_d2_spec
  norm_num

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
