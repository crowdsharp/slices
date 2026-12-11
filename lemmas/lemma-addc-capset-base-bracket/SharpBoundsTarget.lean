import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum.Inv
import Mathlib.Tactic.NormNum.Ineq

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-addc-capset-base-bracket/ -/



/-!
# Cap Set Capacity Bracket: 2 < 2.218 < 2.756 < 3
CrowdSharp Structural Lemma `lemma-addc-capset-base-bracket` (Additive Combinatorics — `summit-capset-roth-sidon`).
-/

namespace CrowdSharp.Lemmas

/-- Locked CrowdSharp lemma specification for `lemma-addc-capset-base-bracket`. -/
def addc_capset_base_bracket : Prop :=
  (2 : ℝ) < 2218 / 1000 ∧ (2218 : ℝ) / 1000 < 2756 / 1000 ∧ (2756 : ℝ) / 1000 < 3

theorem target_lemma : addc_capset_base_bracket := by
  unfold addc_capset_base_bracket
  exact ⟨by norm_num, by norm_num, by norm_num⟩

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
