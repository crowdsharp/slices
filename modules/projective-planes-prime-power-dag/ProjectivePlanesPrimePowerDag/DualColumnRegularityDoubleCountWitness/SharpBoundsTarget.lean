import ProjectivePlanesPrimePowerDag.Specs
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open scoped Classical

namespace ProjectivePlanesPrimePowerDag.DualColumnRegularityDoubleCountWitness


theorem dual_column_regularity_plane_ok : ProjectivePlanesPrimePowerDag.Specs.DualColumnRegularityDoubleCountWitnessSpec := by
  classical
  intro q _ V M binary rowCount meet
  let c (j : Fin V) := ∑ i : Fin V, M i j
  have total : (∑ i : Fin V, ∑ j : Fin V, M i j) = V * (q + 1) := by
    simp [rowCount]
  have cTotal : (∑ j : Fin V, c j) = V * (q + 1) := by
    unfold c
    rw [Finset.sum_comm]
    exact total
  have diag (i : Fin V) : (∑ j : Fin V, M i j * M i j) = q + 1 := by
    rw [← rowCount i]
    apply Finset.sum_congr rfl
    intro j _
    rcases binary i j with h | h <;> simp [h]
  have pairs (i : Fin V) :
      (∑ k : Fin V, ∑ j : Fin V, M i j * M k j) = (q + 1)^2 := by
    let f (k : Fin V) := ∑ j : Fin V, M i j * M k j
    have outside : (∑ k ∈ Finset.univ.erase i, f k) = V - 1 := by
      rw [Finset.sum_const_nat (m := 1)]
      · simp
      · intro k hk
        exact meet i k (Ne.symm (Finset.mem_erase.mp hk).1)
    change (∑ k : Fin V, f k) = (q + 1)^2
    rw [← Finset.sum_erase_add _ f (Finset.mem_univ i), outside]
    change V - 1 + (∑ j : Fin V, M i j * M i j) = (q + 1)^2
    rw [diag]
    have hV : V - 1 = q^2 + q := by simp [V]
    rw [hV]
    ring
  have cSquared : (∑ j : Fin V, (c j)^2) = V * (q + 1)^2 := calc
    _ = ∑ i : Fin V, ∑ k : Fin V, ∑ j : Fin V, M i j * M k j := by
      unfold c
      simp only [pow_two, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro k _
      apply Finset.sum_congr rfl
      intro j _
      exact Nat.mul_comm _ _
    _ = _ := by simp [pairs]
  let d : ℤ := (q : ℤ) + 1
  have cTotalInt : (∑ j : Fin V, (c j : ℤ)) = (V : ℤ) * d := by
    dsimp [d]
    exact_mod_cast cTotal
  have cSquaredInt : (∑ j : Fin V, (c j : ℤ)^2) = (V : ℤ) * d^2 := by
    dsimp [d]
    exact_mod_cast cSquared
  have dev : (∑ j : Fin V, ((c j : ℤ) - d)^2) = 0 := calc
    _ = ∑ j : Fin V, ((c j : ℤ)^2 - (2*d)*(c j : ℤ) + d^2) := by
      apply Finset.sum_congr rfl
      intro j _
      ring
    _ = 0 := by
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, cTotalInt, cSquaredInt]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring
  refine ⟨total, ?_⟩
  intro j
  have hj := (Finset.sum_eq_zero_iff_of_nonneg
    (fun k (_ : k ∈ Finset.univ) => sq_nonneg ((c k : ℤ) - d))).mp dev j (Finset.mem_univ j)
  have he : (c j : ℤ) = d := by nlinarith
  change c j = q + 1
  dsimp [d] at he
  exact_mod_cast he

end ProjectivePlanesPrimePowerDag.DualColumnRegularityDoubleCountWitness
