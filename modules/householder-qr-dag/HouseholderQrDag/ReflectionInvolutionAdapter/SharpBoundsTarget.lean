import HouseholderQrDag.Specs
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
namespace HouseholderQrDag.ReflectionInvolutionAdapter
open HouseholderQrDag.Specs
theorem reflection_involution_ok : ReflectionInvolutionAdapterSpec := by
  intro n v y hv
  let vv := ∑ i : Fin n, (v i) ^ 2
  let vy := ∑ i : Fin n, v i * y i
  let w := householderApply v y
  have hvv : vv ≠ 0 := hv
  have hdot : (∑ i : Fin n, v i * w i) = -vy := by
    calc
      _ = ∑ i : Fin n, (v i * y i - (2 * vy / vv) * (v i) ^ 2) := by
        apply Finset.sum_congr rfl
        intro i _
        change v i * (y i - (2 * vy / vv) * v i) = _
        ring
      _ = vy - (2 * vy / vv) * vv := by
        rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
      _ = -vy := by field_simp <;> ring
  funext i
  change w i - (2 * (∑ j : Fin n, v j * w j) / vv) * v i = y i
  rw [hdot]
  change (y i - (2 * vy / vv) * v i) - (2 * (-vy) / vv) * v i = y i
  field_simp <;> ring
#print axioms reflection_involution_ok
end HouseholderQrDag.ReflectionInvolutionAdapter
