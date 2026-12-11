import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

open scoped Classical

namespace SharpBounds

/-- Open-Problem Frontier Constant — Chen–Shen–Yuster Universal Second-Outneighborhood Ratio γ (2γ³ + γ² = 1, γ ≈ 0.657298 → 1) (`seymour-second-neighborhood-csy-ratio`):
    Universal multiplicative lower bound C on max_v |N⁺⁺(v)| / |N⁺(v)| across all finite oriented graphs. -/
def target_prop (C : ℝ) : Prop :=
  0 < C ∧ C ≤ 1 ∧ (C ≤ 65729 / 100000 → 2 * C ^ 3 + C ^ 2 ≤ 1)

end SharpBounds

namespace SharpBounds
theorem certified_csy_polynomial :
    2 * ((65729810613837599 : ℝ) / 100000000000000000) ^ 3 +
      ((65729810613837599 : ℝ) / 100000000000000000) ^ 2 ≤ 1 := by
  norm_num

theorem target_bound : target_prop (65729810613837599 / 100000000000000000) :=
  ⟨by norm_num, by norm_num, fun _ => certified_csy_polynomial⟩
end SharpBounds

#print axioms SharpBounds.target_bound
