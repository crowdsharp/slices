/- CrowdSharp V8.89.0 — Locked Parametric Transfer Bridge Specification
   Bridge:   bridge-lsmooth-drop-to-nesterov-fista (lsmooth-optimal-stepsize-drop-factor -> nesterov-fista-quadratic-rate-coeff)
   Formula:  C_FISTA = 1 / u  (1/2 -> 2)
   Toolchain: leanprover/lean4:v4.36.0 (--trust=0, zero sorry)
-/
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open scoped Classical

namespace SharpBounds

/-- Locked transfer bridge predicate connecting L-smooth step drop u to FISTA rate prefactor 1 / u. -/
def target_bound : Prop :=
  ∀ (u : ℝ), 0 < u →
    ∀ (K : ℕ) (L R tK gap : ℝ),
      0 < L → 0 ≤ R → 0 ≤ gap →
      (((K : ℝ) + 2) / 2 ≤ tK) →
      ((tK ^ 2) * gap ≤ (1 / (4 * u)) * L * (R ^ 2)) →
      gap ≤ ((1 / u) * L * (R ^ 2)) / (((K : ℝ) + 2) ^ 2)

theorem target_bridge : target_bound := by
  intro u hu K L R t gap hL hR hg ht hpot
  have hK : 0 < (K : ℝ)+2 := by positivity
  have hsq : ((K : ℝ)+2)^2 ≤ 4*t^2 := by
    have hh := mul_nonneg (show 0 ≤ 2*t-((K : ℝ)+2) by linarith only [ht])
      (show 0 ≤ 2*t+((K : ℝ)+2) by linarith only [hK,ht])
    nlinarith only [hh]
  apply (le_div_iff₀ (sq_pos_of_pos hK)).2
  calc
    gap * ((K : ℝ)+2)^2 ≤ 4*(t^2*gap) := by
      nlinarith only [mul_le_mul_of_nonneg_right hsq hg]
    _ ≤ 4 * ((1/(4*u))*L*R^2) := mul_le_mul_of_nonneg_left hpot (by norm_num)
    _ = _ := by field_simp

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bridge
