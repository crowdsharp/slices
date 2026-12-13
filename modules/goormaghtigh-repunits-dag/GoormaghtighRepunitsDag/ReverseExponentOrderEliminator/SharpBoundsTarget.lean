import GoormaghtighRepunitsDag.Specs
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace GoormaghtighRepunitsDag.ReverseExponentOrderEliminator

private theorem repunit_as_sum (x m : ℕ) (hx : 1 < x) :
    (x ^ m - 1) / (x - 1) = ∑ j ∈ Finset.range m, x ^ j := by
  rw [← geom_sum_mul_of_one_le hx.le]
  exact Nat.mul_div_cancel _ (by omega)

theorem reverse_exponent_goormaghtigh_ok : Specs.ReverseExponentOrderEliminatorSpec := by
  intro x y m n hx hxy hm hn he
  have hy : 1 < y := hx.trans hxy
  rw [repunit_as_sum x m hx, repunit_as_sum y n hy] at he
  have h : n < m := by
    by_contra! hmn
    have hbase : (∑ i ∈ Finset.range m, x ^ i) < ∑ i ∈ Finset.range m, y ^ i := by
      apply Finset.sum_lt_sum (fun i _ => Nat.pow_le_pow_left hxy.le i)
      exact ⟨1, Finset.mem_range.mpr (by omega), by simpa using hxy⟩
    have hindex : (∑ i ∈ Finset.range m, y ^ i) ≤ ∑ i ∈ Finset.range n, y ^ i :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.mpr hmn)
        (fun _ _ _ => Nat.zero_le _)
    exact (ne_of_lt (hbase.trans_le hindex)) he
  exact ⟨h, by omega⟩

#print axioms reverse_exponent_goormaghtigh_ok
end GoormaghtighRepunitsDag.ReverseExponentOrderEliminator
