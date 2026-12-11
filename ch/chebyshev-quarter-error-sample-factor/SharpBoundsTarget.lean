import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

open scoped Classical

namespace SharpBounds

/-- Modular Non-Mathlib Component Constant — Chebyshev p ≤ 1/4 Block-Size Sample Multiplier (m ≥ C · σ² / ε² ⟹ σ² / (m ε²) ≤ 1/4) (`chebyshev-quarter-error-sample-factor`):
    Exact sharp sample-size multiplier C = 4 guaranteeing Chebyshev variance tail <= 1/4. -/
def ChebyshevQuarterErrorSampleFactorBound (C : ℝ) : Prop :=
  0 < C ∧
  ∀ (σ ε m : ℝ), 0 < σ → 0 < ε → C * (σ ^ 2) / (ε ^ 2) ≤ m →
    (σ ^ 2) / (m * (ε ^ 2)) ≤ (1 / 4 : ℝ)

end SharpBounds

namespace SharpBounds
theorem target_bound : ChebyshevQuarterErrorSampleFactorBound (4) := by
  refine ⟨by norm_num,?_⟩
  intro σ ε m hs he hh
  have he2 := sq_pos_of_pos he
  have hm := (div_pos (mul_pos (by norm_num : (0:ℝ)<4) (sq_pos_of_pos hs)) he2).trans_le hh
  apply (div_le_iff₀ (mul_pos hm he2)).2
  linarith only [(div_le_iff₀ he2).1 hh]
end SharpBounds

#print axioms SharpBounds.target_bound
