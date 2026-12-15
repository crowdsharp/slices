import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith.Frontend
import Mathlib.Tactic.NormNum

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.lemma_w5_comp_gv_rate_lt_one_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : lemma_w5_comp_gv_rate_lt_one_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w5-comp-gv-rate-lt-one`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w5-comp-gv-rate-lt-one/ (exclude .lake/) -/



namespace CrowdSharp.Lemmas

/-- Gilbert–Varshamov Rate Strictly Below 1 for All δ ∈ (0, 1/2). -/
noncomputable def lemma_w5_comp_gv_rate_lt_one_spec : Prop :=
  ∀ d : ℝ, 0 < d → d < 1 / 2 → 1 + d * (Real.log d / Real.log 2) + (1 - d) * (Real.log (1 - d) / Real.log 2) < 1

theorem target_lemma : lemma_w5_comp_gv_rate_lt_one_spec := by
  intro d hd hd'
  have hp : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h1 : d * (Real.log d / Real.log 2) < 0 :=
    mul_neg_of_pos_of_neg hd (div_neg_of_neg_of_pos (Real.log_neg hd (by linarith only [hd'])) hp)
  have he : 0 < 1-d := by linarith only [hd']
  have h2 : (1-d) * (Real.log (1-d) / Real.log 2) < 0 :=
    mul_neg_of_pos_of_neg he (div_neg_of_neg_of_pos (Real.log_neg he (by linarith only [hd])) hp)
  linarith only [h1,h2]

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
