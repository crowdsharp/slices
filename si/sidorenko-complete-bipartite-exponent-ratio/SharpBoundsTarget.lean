import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open scoped Classical

namespace SharpBounds

/-- Open-Problem Frontier Constant — Exact Sidorenko Exponent Ratio on All Complete Bipartite Graphs K_{a,b} (t(K_{a,b}, W) ≥ t(K₂, W)^{C · ab}, C = 1) (`sidorenko-complete-bipartite-exponent-ratio`):
    Exact Sidorenko exponent multiplier C = 1 across the family of all complete bipartite graphs K_{a,b}. -/
def target_prop (C : ℝ) : Prop :=
  (1 : ℝ) ≤ C ∧
  ∀ {n : ℕ} (hn : 1 ≤ n) (d : Fin n → ℝ),
    (∀ u, 0 ≤ d u ∧ d u ≤ (n : ℝ)) →
    (((∑ u : Fin n, d u) / ((n : ℝ) ^ 2)) ^ (2 * C)) ≤
      ((∑ u : Fin n, (d u) ^ 2) / ((n : ℝ) ^ 3))

end SharpBounds

namespace SharpBounds
theorem target_bound : target_prop (1) := by
  refine ⟨le_rfl, ?_⟩
  intro n hn d hdeg
  rw [show (2 : ℝ) * 1 = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have hn0 : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ d (fun _ => (1 : ℝ))
  have hsq : (∑ u : Fin n, d u)^2 ≤ (∑ u : Fin n, d u ^ 2) * (n : ℝ) := by
    simpa using h
  rw [div_pow]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  convert mul_le_mul_of_nonneg_right hsq (show 0 ≤ (n : ℝ)^3 by positivity) using 1 <;> ring
end SharpBounds

#print axioms SharpBounds.target_bound
