import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

open scoped Classical

namespace SharpBounds

/-- Modular Non-Mathlib Component Constant — Exact 5-Cycle C₅ MAX-CUT SDP Integrality Gap Upper Bound (32 / (25 + 5√5) ≈ 0.88445) (`goemans-williamson-c5-cycle-integrality-gap`):
    Upper bound on the MAX-CUT SDP integrality ratio demonstrated by the 5-cycle C₅. -/
def target_prop (C : ℝ) : Prop :=
  32 / (25 + 5 * Real.sqrt 5) ≤ C

end SharpBounds

namespace SharpBounds
theorem target_bound : target_prop (884458247200068 / 1000000000000000) := by
  have hsq := Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num)
  have hpos := Real.sqrt_nonneg 5
  have hlo : (2236067977499789 : ℝ) / 1000000000000000 ≤ Real.sqrt 5 := by
    by_contra! h
    have hs := (pow_lt_pow_left₀ h hpos (n := 2) (by decide))
    norm_num at hs <;> linarith
  have hden : (0 : ℝ) < 25 + 5 * Real.sqrt 5 := by linarith
  apply (div_le_iff₀ hden).mpr
  linarith only [hlo]
end SharpBounds

#print axioms SharpBounds.target_bound
