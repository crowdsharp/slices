import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum.Ineq
import Mathlib.Tactic.NormNum.Inv

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.addc_sidon_bfr_beats_lindstrom : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : addc_sidon_bfr_beats_lindstrom := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-addc-sidon-bfr-beats-lindstrom`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-addc-sidon-bfr-beats-lindstrom/ (exclude .lake/) -/



/-!
# Balogh–Füredi–Roy (0.998) Strictly Breaks Lindström's 1969 Constant 1
CrowdSharp Structural Lemma `lemma-addc-sidon-bfr-beats-lindstrom` (Additive Combinatorics — `summit-capset-roth-sidon`).
-/

namespace CrowdSharp.Lemmas

/-- Locked CrowdSharp lemma specification for `lemma-addc-sidon-bfr-beats-lindstrom`. -/
def addc_sidon_bfr_beats_lindstrom : Prop :=
  (0 : ℝ) < 998 / 1000 ∧ (998 : ℝ) / 1000 < 1

theorem target_lemma : addc_sidon_bfr_beats_lindstrom := by
  unfold addc_sidon_bfr_beats_lindstrom
  constructor <;> norm_num

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
