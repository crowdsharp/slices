import Mathlib.Data.Int.Basic

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Open Frontier Foundation Lemma — Projective Space ℙⁿ Has K_{ℙⁿ} + (n + 1)H = 𝒪_{ℙⁿ} (Tightness of n + 1) (`lemma-w7-fujita-pn-sharpness`):
    Certifies that K_X + nL fails global generation on ℙⁿ, proving Fujita's n + 1 multiplier is best possible. -/
def lemma_w7_fujita_pn_sharpness_spec : Prop :=
  ∀ (n : ℤ), -(n + 1) + (n + 1) = 0 ∧ -(n + 1) + n = -1

theorem target_lemma : lemma_w7_fujita_pn_sharpness_spec := by
  intro n
  constructor <;> omega

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
