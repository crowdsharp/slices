import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.IntermediateValue

namespace CrowdSharp.Lemmas

/-- Sign-change bridge: if continuous real Z(t) satisfies Z(a) < 0 < Z(b), there exists t ∈ (a, b) with Z(t) = 0. -/
def bridge_hardy_z_sign_change_spec : Prop :=
  ∀ (Z : ℝ → ℝ) (a b : ℝ), a < b →
    ContinuousOn Z (Set.Icc a b) →
    Z a < 0 → 0 < Z b →
    ∃ t ∈ Set.Ioo a b, Z t = 0

theorem target_lemma : bridge_hardy_z_sign_change_spec := by
  intro Z a b hab hZ ha hb
  exact intermediate_value_Ioo hab.le hZ ⟨ha,hb⟩

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
