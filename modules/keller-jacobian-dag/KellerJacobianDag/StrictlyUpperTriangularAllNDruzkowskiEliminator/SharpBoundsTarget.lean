import KellerJacobianDag.Specs

namespace KellerJacobianDag.StrictlyUpperTriangularAllNDruzkowskiEliminator
open Specs

theorem upper_tri_druzkowski_ok : StrictlyUpperTriangularAllNDruzkowskiEliminatorSpec := by
  classical
  intro n A zeroBelow x y he
  by_contra hne
  let D := Finset.univ.filter fun i : Fin n => x i ≠ y i
  have hD : D.Nonempty := by
    by_contra! h
    apply hne
    funext i
    by_contra hi
    exact (Finset.notMem_empty i) (h ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩)
  let i := D.max' hD
  have hi : i ∈ D := Finset.max'_mem D hD
  have hi_ne : x i ≠ y i := (Finset.mem_filter.mp hi).2
  have hj (j : Fin n) (hij : i < j) : x j = y j := by
    by_contra hj
    exact (not_lt_of_ge (D.le_max' _ (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩))) hij
  have hsum : ∑ j, A i j * x j = ∑ j, A i j * y j := by
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hji : j ≤ i
    · rw [zeroBelow i j hji, zero_mul, zero_mul]
    · rw [hj j (lt_of_not_ge hji)]
  have hc := congrFun he i
  change x i + (∑ j, A i j * x j) ^ 3 = y i + (∑ j, A i j * y j) ^ 3 at hc
  rw [hsum] at hc
  exact hi_ne (add_right_cancel hc)

#print axioms upper_tri_druzkowski_ok
end KellerJacobianDag.StrictlyUpperTriangularAllNDruzkowskiEliminator
