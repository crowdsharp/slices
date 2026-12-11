import Mathlib.Data.Int.Basic

/-!
# 3-Term Arithmetic Progression Characterization: a + c = 2b ⇔ b - a = c - b
CrowdSharp Structural Lemma `lemma-addc-3ap-midpoint-char` (Additive Combinatorics — `summit-szemeredi-pfr-kelley-meka-lss`).
-/

namespace CrowdSharp.Lemmas

/-- Locked CrowdSharp lemma specification for `lemma-addc-3ap-midpoint-char`. -/
def addc_3ap_midpoint_char : Prop :=
  ∀ a b c : ℤ, a + c = 2 * b ↔ b - a = c - b

theorem target_lemma : addc_3ap_midpoint_char := by
  intro a b c
  omega

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
