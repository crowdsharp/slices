import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

open scoped Classical

namespace SharpBounds

/-- Modular Non-Mathlib Component Constant — Discrete Lyapunov Energy Contraction Base (γ = β/2) (`lyapunov-half-decay-contraction`):
    Sharp geometric energy contraction base C = 1/2 for discrete Lyapunov systems at γ/β = 1/2. -/
def LyapunovHalfDecayContractionBound (C : ℝ) : Prop :=
  ∀ V : ℕ → ℝ, 0 ≤ V 0 → (∀ k : ℕ, 0 ≤ V k ∧ V (k + 1) ≤ V k - (1 / 2 : ℝ) * V k) →
    ∀ k : ℕ, V k ≤ (C ^ k) * V 0

end SharpBounds

namespace SharpBounds
theorem target_bound : LyapunovHalfDecayContractionBound (1/2) := by
  intro V h0 h k
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ]
    have step := (h k).2
    linarith
end SharpBounds

#print axioms SharpBounds.target_bound
