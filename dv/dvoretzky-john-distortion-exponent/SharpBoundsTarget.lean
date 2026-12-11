import Mathlib.Analysis.SpecialFunctions.Pow.Real

open scoped Classical

namespace SharpBounds

/-- Modular Non-Mathlib Landmark Constant — John Ellipsoid Banach–Mazur Distance Exponent (d_BM(X, ℓ₂ⁿ) ≤ n^C, C = 1/2) (`dvoretzky-john-distortion-exponent`):
    Sharp exponent 1/2 in John's theorem d_BM(X, ℓ₂ⁿ) ≤ √n, serving as the entry point to Milman's proof of Dvoretzky's theorem. -/
def target_pred (C : ℝ) : Prop :=
  (1 : ℝ) / 2 ≤ C ∧ ∀ n : ℕ, 1 ≤ n → (Real.sqrt (n : ℝ)) ≤ ((n : ℝ) ^ C)

end SharpBounds

namespace SharpBounds
theorem target_bound : target_pred (1 / 2) := ⟨le_rfl, fun n _ => (Real.sqrt_eq_rpow (n : ℝ)).le⟩
end SharpBounds

#print axioms SharpBounds.target_bound
