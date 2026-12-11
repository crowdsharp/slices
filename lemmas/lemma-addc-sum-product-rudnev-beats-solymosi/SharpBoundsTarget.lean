import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum.Inv
import Mathlib.Tactic.NormNum.Ineq

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-addc-sum-product-rudnev-beats-solymosi/ -/



/-!
# Rudnev–Stevens (4/3 + 2/1167) Strictly Beats Solymosi (4/3) Below Conjecture (2)
CrowdSharp Structural Lemma `lemma-addc-sum-product-rudnev-beats-solymosi` (Additive Combinatorics — `summit-additive-comb`).
-/

namespace CrowdSharp.Lemmas

/-- Locked CrowdSharp lemma specification for `lemma-addc-sum-product-rudnev-beats-solymosi`. -/
def addc_sum_product_rudnev_beats_solymosi : Prop :=
  ((4 : ℝ) / 3 < (1558 : ℝ) / 1167) ∧ ((1558 : ℝ) / 1167 < 2)

theorem target_lemma : addc_sum_product_rudnev_beats_solymosi := by
  unfold addc_sum_product_rudnev_beats_solymosi
  constructor <;> norm_num

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
