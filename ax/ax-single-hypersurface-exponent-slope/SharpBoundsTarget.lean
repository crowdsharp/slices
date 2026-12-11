import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.Order.Field.Basic

open scoped Classical

namespace SharpBounds

/-- Modular Non-Mathlib Landmark Constant — Ax Theorem Single-Hypersurface q-Adic Divisibility Lower Bound (μ ≥ C · (n − d) / d, C = 1) (`ax-single-hypersurface-exponent-slope`):
    Exact linear slope C = 1 in Ax's theorem μ = ⌈(n − d)/d⌉ ≥ (n − d)/d. -/
def target_pred (C : ℝ) : Prop :=
  0 < C ∧ ∀ (n d : ℕ), 1 ≤ d → d < n →
    C * (((n - d : ℕ) : ℝ) / (d : ℝ)) ≤ (((n - d + d - 1) / d : ℕ) : ℝ)

end SharpBounds

namespace SharpBounds
theorem target_bound : target_pred (1) := by
  refine ⟨zero_lt_one, ?_⟩
  intro n d hd hn
  have hc : n-d ≤ d*((n-d+d-1)/d) := by
    have hmod := Nat.mod_lt (n-d+d-1) (show 0<d by omega)
    have e := Nat.mod_add_div (n-d+d-1) d
    omega
  rw [one_mul]
  apply (div_le_iff₀ (by exact_mod_cast (show 0<d by omega))).2
  have h : ((n-d:ℕ):ℝ) ≤ ((d*((n-d+d-1)/d):ℕ):ℝ) := by exact_mod_cast hc
  simpa only [Nat.cast_mul, mul_comm] using h
end SharpBounds

#print axioms SharpBounds.target_bound
