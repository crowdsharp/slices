import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring


namespace CrowdSharp.Lemmas

/-- Shamir Quadratic Secret Reconstruction Identity -/
noncomputable def lem_b65_shamir_lagrange_deg2_spec : Prop :=
  ∀ s a b : ℝ,
    let f := fun x : ℝ => s + a * x + b * x ^ 2
    3 * f 1 - 3 * f 2 + f 3 = s

theorem target_lemma : lem_b65_shamir_lagrange_deg2_spec := by
  intro s a b
  dsimp
  ring

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
