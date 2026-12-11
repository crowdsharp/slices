import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

open scoped Classical

namespace SharpBounds

/-- Modular Non-Mathlib Component Constant — Gilmer–Alweiss–Huang–Sellke Information-Theoretic Union-Closed Frequency Constant ((3 − √5)/2) (`gilmer-ahls-union-closed-frequency-floor`):
    Exact i.i.d. Shannon-entropy threshold (3 − √5)/2 for the most frequent element in any finite union-closed family. -/
def target_prop (C : ℝ) : Prop :=
  0 < C ∧ C ≤ (3 - Real.sqrt 5) / 2

end SharpBounds

namespace SharpBounds
theorem target_bound : target_prop (381966011250105151 / 1000000000000000000) := by
  refine ⟨by norm_num, ?_⟩
  have hs : Real.sqrt 5 ≤ (2236067977499789698 : ℝ) / 1000000000000000000 :=
    Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  linarith only [hs]
end SharpBounds

#print axioms SharpBounds.target_bound
