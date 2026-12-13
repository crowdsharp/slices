import HouseholderQrDag.Specs
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
namespace HouseholderQrDag.ReflectionNormPreservationAdapter
open HouseholderQrDag.Specs
theorem reflection_norm_preservation_ok : ReflectionNormPreservationAdapterSpec := by
  intro n v y hv
  let vv := ∑ i : Fin n, (v i) ^ 2
  let vy := ∑ i : Fin n, v i * y i
  let c := 2 * vy / vv
  have hvv : vv ≠ 0 := hv
  calc
    _ = ∑ i : Fin n, ((y i) ^ 2 - (2 * c) * (v i * y i) + c ^ 2 * (v i) ^ 2) := by
      apply Finset.sum_congr rfl
      intro i _
      change (y i - c * v i) ^ 2 = _
      ring
    _ = (∑ i : Fin n, (y i) ^ 2) - (2 * c) * vy + c ^ 2 * vv := by
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    _ = _ := by
      dsimp only [c]
      field_simp <;> ring
#print axioms reflection_norm_preservation_ok
end HouseholderQrDag.ReflectionNormPreservationAdapter
