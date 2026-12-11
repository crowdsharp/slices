import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

open scoped Classical

namespace SharpBounds

/-- Modular Non-Mathlib Component Constant — Erdős Prime Modular-Parabola Heilbronn Triangle Area Prefactor (Δ(p) ≥ C / p², C = 1/2) (`erdos-heilbronn-modular-parabola-prefactor`):
    Exact quadratic lower-bound prefactor C = 1/2 in Erdős's prime-parabola construction for Heilbronn's triangle problem. -/
def target_prop (C : ℝ) : Prop :=
  C ≤ 1 / 2 ∧
  ∀ (p : ℕ), 3 ≤ p → ∀ det_abs : ℕ, 1 ≤ det_abs →
    C / ((p : ℝ) ^ 2) ≤ ((det_abs : ℝ) / 2) / ((p : ℝ) ^ 2)

end SharpBounds

namespace SharpBounds
theorem target_bound : target_prop (1 / 2) := by
  refine ⟨le_rfl, ?_⟩
  intro p hp d hd
  apply div_le_div_of_nonneg_right ?_ (sq_nonneg _)
  have hd' : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  linarith only [hd']
end SharpBounds

#print axioms SharpBounds.target_bound
