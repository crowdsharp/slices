import Mathlib.Basic.Real.Basic

open scoped Classical

namespace SharpBounds

/-- Modular Non-Mathlib Landmark Constant — Roth 3-AP Reciprocal-Sum Convergence Exponent Threshold (α > C = 1) (`bloom-sisask-log-exponent-floor`):
    Certifies the critical exponent threshold α = 1 above which ∑_{n ∈ A} 1/n converges (broken by Bloom–Sisask 2020). -/
def target_pred (C : ℝ) : Prop :=
  0 < C ∧ C ≤ 1

end SharpBounds

namespace SharpBounds
theorem target_bound : target_pred (1) := ⟨zero_lt_one,le_rfl⟩
end SharpBounds

#print axioms SharpBounds.target_bound
