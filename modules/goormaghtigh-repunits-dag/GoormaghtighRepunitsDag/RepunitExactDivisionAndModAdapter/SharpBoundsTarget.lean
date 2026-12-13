import GoormaghtighRepunitsDag.Specs
import Mathlib.Algebra.Ring.GeomSum

open scoped Classical

namespace GoormaghtighRepunitsDag.RepunitExactDivisionAndModAdapter


theorem repunit_exact_div_mod_ok : GoormaghtighRepunitsDag.Specs.RepunitExactDivisionAndModAdapterSpec := by
  intro x m hx hm
  have hxe : x - 1 + 1 = x := Nat.sub_add_cancel (by omega)
  have hprod := geom_sum_mul_add (x - 1) m
  rw [hxe, Nat.mul_comm] at hprod
  have hdiv : x - 1 ∣ x ^ m - 1 :=
    ⟨∑ i ∈ Finset.range m, x ^ i, by omega⟩
  refine ⟨Nat.mul_div_cancel_left' hdiv, ?_⟩
  rw [← Nat.geomSum_eq (show 2 ≤ x by omega)]
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  rw [Finset.sum_range_succ', pow_zero]
  simp_rw [pow_succ]
  rw [← Finset.sum_mul]
  simp [Nat.mod_eq_of_lt hx]

end GoormaghtighRepunitsDag.RepunitExactDivisionAndModAdapter
