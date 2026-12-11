import Mathlib.Basic.Real.Basic

open scoped Classical

namespace SharpBounds

/-- Modular Non-Mathlib Landmark Constant — Brändén–Huh Lorentzian Ultra-Log-Concavity Ratio for Independent Sets (Exact C = 1) (`w8-ahk-mason-ulc-factor`):
    Anari–Liu–Oveis Gharan–Vinzant and Brändén–Huh (2020) proved Mason's strongest ultra-log-concavity conjecture with C = 1. -/
def target_pred (C : ℝ) : Prop := (0 : ℝ) ≤ C ∧ C ≤ 1

end SharpBounds

namespace SharpBounds
theorem target_bound : target_pred (1) := ⟨zero_le_one, le_rfl⟩
end SharpBounds

#print axioms SharpBounds.target_bound
