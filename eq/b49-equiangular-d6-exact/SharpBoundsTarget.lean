import Mathlib.Analysis.Real.Sqrt
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace SharpBounds

/-- Airtight Mathlib-bound spec for equiangular lines in `ℝ^6` (`N(6) ≥ C`):
    existence of `M` unit vectors (`C ≤ M`) and common angle cosine `α ∈ [0, 1)` such that
    `|⟨v_i, v_j⟩| = α` for all `i ≠ j`. -/
def target_pred (C : ℝ) : Prop :=
  ∃ (M : ℕ) (v : Fin M → Fin 6 → ℝ) (α : ℝ),
    C ≤ (M : ℝ) ∧ 0 ≤ α ∧ α < 1 ∧
    (∀ i : Fin M, (∑ k : Fin 6, (v i k) ^ 2) = 1) ∧
    (∀ i j : Fin M, i ≠ j → |∑ k : Fin 6, v i k * v j k| = α)

end SharpBounds

namespace SharpBounds
private def Z : Fin 16 → Fin 6 → ℤ :=
  ![![-1, -1, -1, -1, 1, 1], ![-1, -1, -1, 1, -1, 1], ![-1, -1, 1, -1, -1, 1], ![-1, -1, 1, 1, 1, 1], ![-1, 1, -1, -1, -1, 1], ![-1, 1, -1, 1, 1, 1], ![-1, 1, 1, -1, 1, 1], ![-1, 1, 1, 1, -1, 1], ![1, -1, -1, -1, -1, 1], ![1, -1, -1, 1, 1, 1], ![1, -1, 1, -1, 1, 1], ![1, -1, 1, 1, -1, 1], ![1, 1, -1, -1, 1, 1], ![1, 1, -1, 1, -1, 1], ![1, 1, 1, -1, -1, 1], ![1, 1, 1, 1, 1, 1]]

private theorem normalized_dot {M d : ℕ} (z : Fin M → Fin d → ℤ)
    (L : ℤ) (hL : 0 < L) (i j : Fin M) :
    (∑ k, ((z i k : ℝ) / Real.sqrt L) * ((z j k : ℝ) / Real.sqrt L)) =
      ((∑ k, z i k * z j k : ℤ) : ℝ) / L := by
  have h : (0:ℝ) < L := by exact_mod_cast hL
  have hs := Real.sq_sqrt h.le
  push_cast
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro k _
  rw [div_mul_div_comm, ← sq, hs]

theorem target_bound : target_pred (16) := by
  let v (i : Fin 16) (k : Fin 6) : ℝ := (Z i k : ℝ) / Real.sqrt (6 : ℤ)
  have diag : ∀ i, (∑ k, Z i k * Z i k) = 6 := by decide
  have unit (i : Fin 16) : ∑ k, v i k ^ 2 = 1 := by
    simp only [v,sq,normalized_dot Z (6 : ℤ) (by decide),diag]
    norm_num
  have pair : ∀ i j, i ≠ j → ((∑ k, Z i k * Z j k) = 2 ∨ (∑ k, Z i k * Z j k) = -2) := by decide
  refine ⟨16, v, (2:ℝ)/6, by norm_num, by norm_num, by norm_num, unit, ?_⟩
  intro i j hij
  simp only [v, normalized_dot Z (6 : ℤ) (by decide)]
  rcases pair i j hij with h | h <;> rw [h] <;> norm_num
end SharpBounds

#print axioms SharpBounds.target_bound
