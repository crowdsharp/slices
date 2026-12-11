import Mathlib.Basic.Real.Basic

open scoped Classical

namespace SharpBounds

/-- Modular Non-Mathlib Component Constant — Caputo–Liggett–Richthammer Interchange-to-Random-Walk Spectral Gap Ratio (λ₁(ℐ) / λ₁(RW) = 1) (`aldous-interchange-rw-gap-ratio`):
    Universal ratio constant C = 1 in Aldous's Spectral Gap Theorem proved by Caputo, Liggett, and Richthammer. -/
def target_prop (C : ℝ) : Prop :=
  C ≤ 1 ∧ ∀ lam : ℝ, 0 ≤ lam → C * lam ≤ lam

end SharpBounds

namespace SharpBounds
theorem target_bound : target_prop (1) :=
  ⟨le_rfl, fun lam _ => (one_mul lam).le⟩
end SharpBounds

#print axioms SharpBounds.target_bound
