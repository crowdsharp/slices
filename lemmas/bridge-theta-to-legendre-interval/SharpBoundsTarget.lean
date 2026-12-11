import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith

namespace CrowdSharp.Lemmas

noncomputable def bridgeTheta (x : ℝ) : ℝ :=
  ∑ p ∈ (Finset.Icc 1 (Nat.floor x)).filter Nat.Prime, Real.log (p : ℝ)

/-- Direct algebraic bridge: |θ(t) - t| ≤ ε t at x and (1+δ)x with δ > 2ε/(1-ε) forces θ((1+δ)x) > θ(x). -/
def bridge_theta_short_interval_spec : Prop :=
  ∀ (x ε δ : ℝ), 0 < x → 0 ≤ ε → ε < 1 → 2 * ε / (1 - ε) < δ →
    |bridgeTheta x - x| ≤ ε * x →
    |bridgeTheta ((1 + δ) * x) - (1 + δ) * x| ≤ ε * ((1 + δ) * x) →
    bridgeTheta x < bridgeTheta ((1 + δ) * x)

theorem target_lemma : bridge_theta_short_interval_spec := by
  intro x e d hx he h1 hd h0 h2
  have hgap := (div_lt_iff₀ (sub_pos.mpr h1)).1 hd
  have pos := mul_lt_mul_of_pos_right hgap hx
  nlinarith only [(abs_le.mp h0).2, (abs_le.mp h2).1,pos]

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
