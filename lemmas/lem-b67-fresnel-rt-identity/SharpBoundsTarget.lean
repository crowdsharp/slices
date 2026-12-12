import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring


namespace CrowdSharp.Lemmas

/-- Fresnel Reflectance-Transmittance Identity: (n₁-n₂)² + 4n₁n₂ = (n₁+n₂)² -/
noncomputable def lem_b67_fresnel_rt_identity_spec : Prop :=
  ∀ n1 n2 : ℝ, (n1 - n2) ^ 2 + 4 * n1 * n2 = (n1 + n2) ^ 2

theorem target_lemma : lem_b67_fresnel_rt_identity_spec := by
  intro n₁ n₂
  ring

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
