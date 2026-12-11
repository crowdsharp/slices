import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

open scoped Classical

namespace SharpBounds

/-- Modular Non-Mathlib Component Constant — Batson–Spielman–Srivastava Twice-Ramanujan Linear Sparsifier Condition Ratio ((√d + 1)/(√d − 1))² at d = 2 (`bss-linear-spectral-sparsifier-factor`):
    Certified spectral condition ratio ((√d + 1)/(√d − 1))² = 17 + 12√2 of a 2n-edge Batson–Spielman–Srivastava sparsifier. -/
def target_prop (C : ℝ) : Prop :=
  17 + 12 * Real.sqrt 2 ≤ C

end SharpBounds

namespace SharpBounds
theorem target_bound : target_prop (339705627484771406 / 10000000000000000) := by
  have hs : Real.sqrt (2:ℝ) ≤ ((339705627484771406 / 10000000000000000 : ℝ)-17)/12 :=
    Real.sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩
  change 17+12*Real.sqrt 2 ≤ _
  linarith only [hs]
end SharpBounds

#print axioms SharpBounds.target_bound
