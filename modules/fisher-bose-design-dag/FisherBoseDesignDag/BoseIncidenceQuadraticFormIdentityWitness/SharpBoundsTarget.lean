import FisherBoseDesignDag.Specs
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

open scoped Classical

namespace FisherBoseDesignDag.BoseIncidenceQuadraticFormIdentityWitness


theorem bose_quad_form_id_ok : FisherBoseDesignDag.Specs.BoseIncidenceQuadraticFormIdentityWitnessSpec := by
  classical
  intro v b lam M c hbin hp
  let d (i : Fin v) : ℝ := ((∑ j : Fin b, M i j : ℕ) : ℝ) - (lam : ℝ)
  let L : ℝ := lam
  let U (i : Fin v) (k : Fin b) : ℝ := M i k
  have gram (i j : Fin v) : (∑ k : Fin b, U i k * U j k) = L + if i = j then d j else 0 := by
    by_cases hij : i = j
    · subst i
      simp only [ite_true, L, d, add_sub_cancel]
      push_cast
      apply Finset.sum_congr rfl
      intro k _
      rcases hbin j k with h | h <;> simp [U, h]
    · simp only [U, hij, ite_false, add_zero, L, ← Nat.cast_mul, ← Nat.cast_sum, hp i j hij]
  change (∑ k : Fin b, (∑ i : Fin v, c i * U i k)^2) =
    (∑ i : Fin v, d i * (c i)^2) + L * (∑ i : Fin v, c i)^2
  calc
    _ = ∑ k : Fin b, ∑ i : Fin v, ∑ j : Fin v, (c i * c j) * (U i k * U j k) := by
      apply Finset.sum_congr rfl
      intro k _
      rw [pow_two, Finset.sum_mul]
      simp only [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      ring
    _ = ∑ i : Fin v, ∑ j : Fin v, ∑ k : Fin b, (c i * c j) * (U i k * U j k) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      exact Finset.sum_comm
    _ = ∑ i : Fin v, ∑ j : Fin v, (c i * c j) * (L + if i = j then d j else 0) := by
      simp only [← Finset.mul_sum, gram]
    _ = _ := by
      simp only [mul_add, Finset.sum_add_distrib, mul_ite, mul_zero, Finset.sum_ite_eq,
        Finset.mem_univ, ite_true, mul_assoc, ← Finset.sum_mul, ← Finset.mul_sum]
      have hdiag : (∑ i : Fin v, c i * (c i * d i)) = ∑ i : Fin v, d i * (c i)^2 := by
        apply Finset.sum_congr rfl
        intro i _
        ring
      rw [hdiag]
      ring

end FisherBoseDesignDag.BoseIncidenceQuadraticFormIdentityWitness
