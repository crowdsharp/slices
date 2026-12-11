import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

open scoped Classical

namespace SharpBounds

/-- Modular Non-Mathlib Component Constant — Knill–Laflamme Quantum Singleton Bound Redundancy Factor ((n − k) / (d − 1) ≥ C = 2, Twice Classical Singleton!) (`quantum-singleton-redundancy-factor`):
    Exact sharp slope C = 2 in the Knill-Laflamme Quantum Singleton Bound n - k >= C * (d - 1). -/
def QuantumSingletonRedundancyFactorBound (C : ℝ) : Prop :=
  ∀ (n k d : ℕ) (SA SB SC : ℝ),
    1 ≤ k → 2 ≤ d → 2 * (d - 1) ≤ n →
    (k : ℝ) + SA ≤ SB + SC →
    (k : ℝ) + SB ≤ SA + SC →
    SC ≤ ((n - 2 * (d - 1) : ℕ) : ℝ) →
    C * ((d - 1 : ℕ) : ℝ) ≤ ((n : ℝ) - (k : ℝ))

end SharpBounds

namespace SharpBounds
theorem target_bound : QuantumSingletonRedundancyFactorBound (2) := by
  intro n k d a b c _ _ hn h1 h2 h3
  rw [Nat.cast_sub hn,Nat.cast_mul,Nat.cast_ofNat] at h3
  linarith
end SharpBounds

#print axioms SharpBounds.target_bound
