import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

open scoped Classical

namespace SharpBounds

/-- Modular Non-Mathlib Component Constant — Polyak–Łojasiewicz Single-Step Contraction Rate Factor (f(x⁺) − f* ≤ (1 − C · μ / L)(f(x) − f*)) (`pl-gradient-contraction-rate-factor`):
    Exact sharp linear-contraction rate multiplier C = 1 under Polyak-Lojasiewicz dominance and L-smoothness. -/
def PlGradientContractionRateFactorBound (C : ℝ) : Prop :=
  ∀ (μ L f f_next f_star g2 : ℝ),
    0 < μ → μ ≤ L → f_star ≤ f_next → f_star ≤ f →
    2 * μ * (f - f_star) ≤ g2 →
    f_next ≤ f - g2 / (2 * L) →
    (f_next - f_star) ≤ (1 - C * (μ / L)) * (f - f_star)

end SharpBounds

namespace SharpBounds
theorem target_bound : PlGradientContractionRateFactorBound (1) := by
  intro μ L f fn z g hm hL hfn hf hpl hd
  have hl : 0<L := hm.trans_le hL
  have he : g/(2*L) ≤ f-fn := by linarith
  have hh := (div_le_iff₀ (by linarith : 0<2*L)).1 he
  field_simp [hl.ne']
  nlinarith
end SharpBounds

#print axioms SharpBounds.target_bound
