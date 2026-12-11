import Mathlib.Data.ZMod.Basic

/-!
# Cap Set Characterization in 𝔽₃: Distinct x, y, z Form a 3-AP iff x + y + z = 0
CrowdSharp Structural Lemma `lemma-addc-f3-3ap-zero-sum` (Additive Combinatorics — `summit-capset-roth-sidon`).
-/

namespace CrowdSharp.Lemmas

/-- Locked CrowdSharp lemma specification for `lemma-addc-f3-3ap-zero-sum`. -/
def addc_f3_3ap_zero_sum : Prop :=
  ∀ x y z : ZMod 3, x + z = 2 * y ↔ x + y + z = 0

theorem target_lemma : addc_f3_3ap_zero_sum := by
  unfold addc_f3_3ap_zero_sum
  decide

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
