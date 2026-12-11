import Mathlib.Analysis.Real.Sqrt
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace SharpBounds

/-- Airtight Mathlib-bound spec for Tammes spherical code of `12` points on `S²`:
    existence of `12` unit vectors in `ℝ³` with pairwise inner products `≤ C` (smaller `C` = larger minimum angular separation). -/
def target_pred (C : ℝ) : Prop :=
  ∃ v : Fin 12 → Fin 3 → ℝ,
    (∀ i : Fin 12, (∑ k : Fin 3, (v i k) ^ 2) = 1) ∧
    (∀ i j : Fin 12, i ≠ j → (∑ k : Fin 3, v i k * v j k) ≤ C)

end SharpBounds

namespace SharpBounds
private def Z : Fin 12 → Fin 3 → ℤ :=
  ![![0, -1000000000, -1618033989], ![0, -1000000000, 1618033989], ![0, 1000000000, -1618033989], ![0, 1000000000, 1618033989], ![-1000000000, -1618033989, 0], ![-1000000000, 1618033989, 0], ![1000000000, -1618033989, 0], ![1000000000, 1618033989, 0], ![-1618033989, 0, -1000000000], ![1618033989, 0, -1000000000], ![-1618033989, 0, 1000000000], ![1618033989, 0, 1000000000]]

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

theorem target_bound : target_pred (1618033989559252121 / 3618033989559252121) := by
  let v (i : Fin 12) (k : Fin 3) : ℝ := (Z i k : ℝ) / Real.sqrt (3618033989559252121 : ℤ)
  have diag : ∀ i, (∑ k, Z i k * Z i k) = 3618033989559252121 := by decide
  have unit (i : Fin 12) : ∑ k, v i k ^ 2 = 1 := by
    simp only [v,sq,normalized_dot Z (3618033989559252121 : ℤ) (by decide),diag]
    norm_num
  have pair : ∀ i j, i ≠ j → (∑ k, Z i k * Z j k) ≤ 1618033989559252121 := by decide
  refine ⟨v,unit,?_⟩
  intro i j hij
  simp only [v, normalized_dot Z (3618033989559252121 : ℤ) (by decide)]
  have h : ((∑ k, Z i k * Z j k : ℤ) : ℝ) ≤ (1618033989559252121:ℝ) := by exact_mod_cast pair i j hij
  apply (div_le_iff₀ (by norm_num : (0:ℝ) < 3618033989559252121)).2
  linarith
end SharpBounds

#print axioms SharpBounds.target_bound
