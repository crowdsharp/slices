import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Mass Gap Exponential Decay Bound: Δ > 0, t ≥ 0 ⇒ exp(-Δ t) ≤ 1
CrowdSharp Structural Lemma `lemma-mill-ym-mass-gap-exp-decay` (Millennium Buildup — `summit-millennium-yang-mills-mass-gap`).
-/

namespace CrowdSharp.Lemmas

/-- Locked CrowdSharp lemma specification for `lemma-mill-ym-mass-gap-exp-decay`. -/
def mill_ym_mass_gap_exp_decay : Prop :=
  ∀ Δ t : ℝ, 0 < Δ → 0 ≤ t → 0 < Real.exp (-(Δ * t)) ∧ Real.exp (-(Δ * t)) ≤ 1

theorem target_lemma : mill_ym_mass_gap_exp_decay := by
  intro Δ t hΔ ht
  refine ⟨Real.exp_pos _, ?_⟩
  have h : -(Δ * t) ≤ 0 := neg_nonpos.mpr (mul_nonneg hΔ.le ht)
  simpa using Real.exp_le_exp.mpr h

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
