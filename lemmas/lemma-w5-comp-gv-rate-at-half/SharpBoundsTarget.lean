import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.NormNum

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.lemma_w5_comp_gv_rate_at_half_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : lemma_w5_comp_gv_rate_at_half_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w5-comp-gv-rate-at-half`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w5-comp-gv-rate-at-half/ (exclude .lake/) -/



namespace CrowdSharp.Lemmas

/-- Gilbert–Varshamov Rate Vanishes at Relative Distance δ = 1/2. -/
noncomputable def lemma_w5_comp_gv_rate_at_half_spec : Prop :=
  1 + (1 / 2 : ℝ) * (Real.log (1 / 2 : ℝ) / Real.log 2) + (1 / 2 : ℝ) * (Real.log (1 / 2 : ℝ) / Real.log 2) = 0

theorem target_lemma : lemma_w5_comp_gv_rate_at_half_spec := by
  unfold lemma_w5_comp_gv_rate_at_half_spec
  have hp : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [Real.log_div (by norm_num) (by norm_num),Real.log_one,zero_sub,neg_div,div_self hp.ne']
  norm_num

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
