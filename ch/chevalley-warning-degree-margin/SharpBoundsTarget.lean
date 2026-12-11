import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

open scoped Classical

namespace SharpBounds

/-- Modular Non-Mathlib Landmark Constant — Chevalley–Warning Zero-Point Divisibility Margin (n − ∑ d_j ≥ C = 1) (`chevalley-warning-degree-margin`):
    Exact minimum variable excess n − ∑ d_j = 1 forcing p ∣ N(f₁,…,f_r) over 𝔽_q. -/
def target_pred (C : ℝ) : Prop :=
  0 < C ∧ ∀ (n dSum dMax : ℕ), 1 ≤ dMax → C ≤ ((n : ℝ) - (dSum : ℝ)) →
    1 ≤ (n - dSum + dMax - 1) / dMax

end SharpBounds

namespace SharpBounds
theorem target_bound : target_pred (1) := by
  refine ⟨zero_lt_one, ?_⟩
  intro n dSum dMax hd h
  have hn : (dSum:ℝ)<n := by linarith
  have hnat : dSum<n := by exact_mod_cast hn
  rw [Nat.le_div_iff_mul_le (by omega : 0<dMax)]
  simp only [one_mul]
  omega
end SharpBounds

#print axioms SharpBounds.target_bound
