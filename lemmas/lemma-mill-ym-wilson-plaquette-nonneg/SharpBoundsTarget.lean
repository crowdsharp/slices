import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Wilson Lattice Plaquette Action Nonnegativity: 1 - cos θ ≥ 0
CrowdSharp Structural Lemma `lemma-mill-ym-wilson-plaquette-nonneg` (Millennium Buildup — `summit-millennium-yang-mills-mass-gap`).
-/

namespace CrowdSharp.Lemmas

/-- Locked CrowdSharp lemma specification for `lemma-mill-ym-wilson-plaquette-nonneg`. -/
def mill_ym_wilson_plaquette_nonneg : Prop :=
  ∀ θ : ℝ, 1 - Real.cos θ ≥ 0

theorem target_lemma : mill_ym_wilson_plaquette_nonneg := by
  intro θ
  exact sub_nonneg.mpr (Real.cos_le_one θ)

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
