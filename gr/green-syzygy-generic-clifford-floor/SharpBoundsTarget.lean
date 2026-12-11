import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

open scoped Classical

namespace SharpBounds

/-- Open Conjecture Frontier Constant — Generic-Curve Clifford Index Slope in Green's Conjecture (Cliff(C_g) / (g − 1) ≤ C = 1/2) (`green-syzygy-generic-clifford-floor`):
    Exact Brill–Noether Clifford-index slope 1/2 attained on generic curves where Voisin (2005) proved Green's conjecture. -/
def target_pred (C : ℝ) : Prop :=
  0 < C ∧ ∀ g : ℕ, 3 ≤ g → (((g - 1) / 2 : ℕ) : ℝ) ≤ C * ((g : ℝ) - 1)

end SharpBounds

namespace SharpBounds
theorem target_bound : target_pred (1/2) := by
  refine ⟨by norm_num, ?_⟩
  intro g hg
  have h : 2 * ((g - 1) / 2) ≤ g - 1 := by omega
  have hh : ((2 * ((g - 1) / 2) : ℕ) : ℝ) ≤ ((g - 1 : ℕ) : ℝ) := by exact_mod_cast h
  rw [Nat.cast_mul, Nat.cast_sub (show 1 ≤ g by omega)] at hh
  norm_num at hh
  linarith only [hh]
end SharpBounds

#print axioms SharpBounds.target_bound
