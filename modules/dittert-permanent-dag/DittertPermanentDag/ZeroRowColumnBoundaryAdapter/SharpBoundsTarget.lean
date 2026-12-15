import DittertPermanentDag.Specs
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Tactic.Linarith
namespace DittertPermanentDag.ZeroRowColumnBoundaryAdapter
open DittertPermanentDag.Specs
theorem zero_row_col_boundary_ok : ZeroRowColumnBoundaryAdapterSpec := by
  intro amgm n hn A hA htotal hzero
  obtain ⟨hratio, hprod⟩ := amgm n hn
  have hrows := hprod (fun i => ∑ j : Fin n, A i j)
    (fun i => Finset.sum_nonneg (fun j _ => hA i j)) htotal
  have hcols := hprod (fun j => ∑ i : Fin n, A i j)
    (fun j => Finset.sum_nonneg (fun i _ => hA i j)) (by rw [Finset.sum_comm]; exact htotal)
  have hperm : 0 ≤ matrixPerm A := by
    unfold matrixPerm
    exact Finset.sum_nonneg (fun σ _ => Finset.prod_nonneg (fun i _ => hA i (σ i)))
  rcases hzero with ⟨i, hi⟩ | ⟨j, hj⟩
  · rw [Finset.prod_eq_zero (Finset.mem_univ i) hi]
    linarith only [hcols, hperm, hratio]
  · have h : (∏ j : Fin n, ∑ i : Fin n, A i j) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ j) hj
    rw [h]
    linarith only [hrows, hperm, hratio]
#print axioms zero_row_col_boundary_ok
end DittertPermanentDag.ZeroRowColumnBoundaryAdapter
