import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.NumberTheory.Pell
import Mathlib.Algebra.Ring.Int.Parity

namespace SharpBounds

/-- Verified Pell prefix `[2, C]`: every non-square `D ∈ [2, C]` admits `x, y ≥ 1` with `x² = D y² + 1`. -/
def target_pred (C : ℝ) : Prop :=
  2 ≤ C ∧ ∀ D : ℕ, 2 ≤ D → (D : ℝ) ≤ C → (∀ k : ℕ, k ^ 2 ≠ D) →
    ∃ x y : ℕ, 1 ≤ y ∧ x ^ 2 = D * y ^ 2 + 1

end SharpBounds

namespace SharpBounds

theorem target_bound : target_pred (1000000 : ℝ) := by
  refine ⟨by norm_num, fun D hD _ hsq => ?_⟩
  have hnon : ¬ IsSquare (D : ℤ) := by
    rw [Int.isSquare_natCast_iff]
    rintro ⟨k,hk⟩
    exact hsq k (by simpa [pow_two] using hk.symm)
  obtain ⟨sol,hx,hy⟩ := Pell.Solution₁.exists_pos_of_not_isSquare
    (by omega : (0 : ℤ) < (D : ℤ)) hnon
  refine ⟨sol.x.toNat,sol.y.toNat,by omega,?_⟩
  have hr : sol.x^2 = (D : ℤ)*sol.y^2+1 := by linarith [sol.prop]
  exact_mod_cast (show ((sol.x.toNat : ℤ)^2) = (D:ℤ)*(sol.y.toNat:ℤ)^2+1 by
    simpa only [Int.toNat_of_nonneg (by omega : 0 ≤ sol.x),
      Int.toNat_of_nonneg (by omega : 0 ≤ sol.y)] using hr)
end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
