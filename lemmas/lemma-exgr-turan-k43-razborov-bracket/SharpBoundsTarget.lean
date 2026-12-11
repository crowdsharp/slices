import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum.Inv
import Mathlib.Tactic.NormNum.Ineq

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-exgr-turan-k43-razborov-bracket/ -/



/-!
# Turán K_4^{(3)} Density Bracket: 5/9 < 0.561666 and Difference < 0.006111
CrowdSharp Structural Lemma `lemma-exgr-turan-k43-razborov-bracket` (Extremal & Ramsey Graph Theory — `summit-hypergraph-property-b-steiner`).
-/

namespace CrowdSharp.Lemmas

/-- Locked CrowdSharp lemma specification for `lemma-exgr-turan-k43-razborov-bracket`. -/
def exgr_turan_k43_razborov_bracket : Prop :=
  (5 : ℝ) / 9 < 561666 / 1000000 ∧ (561666 : ℝ) / 1000000 - (5 : ℝ) / 9 < 6111 / 1000000

theorem target_lemma : exgr_turan_k43_razborov_bracket := by
  unfold exgr_turan_k43_razborov_bracket
  constructor <;> norm_num

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
