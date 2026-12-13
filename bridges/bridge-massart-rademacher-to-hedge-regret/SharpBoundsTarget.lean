/- CrowdSharp V8.88.0 — Locked Parametric Transfer Bridge Specification
   Bridge:   bridge-massart-rademacher-to-hedge-regret (massart-rademacher-rate-const -> hedge-regret-squared-coeff)
   Formula:  C_Hedge = u / 4  (2 -> 1/2)
   Toolchain: leanprover/lean4:v4.36.0 (--trust=0, zero sorry)
-/
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Positivity

open scoped Classical

namespace SharpBounds

/-- Locked transfer bridge predicate connecting `massart-rademacher-rate-const` to `hedge-regret-squared-coeff`. -/
def target_bound : Prop :=
  ∀ (u : ℝ),
    (∀ (N : ℕ) (R_rad μ : ℝ),
      2 ≤ N → 0 ≤ R_rad → 0 ≤ μ →
      (∀ s : ℝ, 0 < s → μ ≤ (Real.log (N : ℝ)) / s + (s * (R_rad ^ 2)) / 2) →
      μ ^ 2 ≤ u * Real.log (N : ℝ) * (R_rad ^ 2)) →
    (∀ (N T : ℕ) (R : ℝ),
      2 ≤ N → 1 ≤ T → 0 ≤ R →
      (∀ η : ℝ, 0 < η → R ≤ (Real.log (N : ℝ)) / η + (η * (T : ℝ)) / 8) →
      R ^ 2 ≤ (u / 4) * (T : ℝ) * Real.log (N : ℝ))

theorem target_bridge : target_bound := by
  intro u h N T R hN hT hR hregret
  let r : ℝ := Real.sqrt (T : ℝ) / 2
  have hr : r^2 = (T : ℝ)/4 := by
    dsimp [r]
    rw [div_pow, Real.sq_sqrt (by positivity)]
    norm_num
  have hh := h N r R hN (by dsimp [r]; positivity) hR (fun η hη => ?_)
  · rw [hr] at hh
    nlinarith only [hh]
  · rw [hr]
    linarith only [hregret η hη]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bridge
