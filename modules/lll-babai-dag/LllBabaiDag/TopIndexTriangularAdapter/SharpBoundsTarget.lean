import LllBabaiDag.Specs
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Max

open scoped Classical

namespace LllBabaiDag.TopIndexTriangularAdapter


theorem top_index_triangular_ok : LllBabaiDag.Specs.TopIndexTriangularAdapterSpec := by
  classical
  intro n b bs μ z hμ hb hz
  let I := Finset.univ.filter (fun i : Fin n => z i ≠ 0)
  have hI : I.Nonempty := by
    obtain ⟨i, hi⟩ := hz
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
  let m := I.max' hI
  have hm : z m ≠ 0 := (Finset.mem_filter.mp (Finset.max'_mem I hI)).2
  have hzero (i : Fin n) (hi : m < i) : z i = 0 := by
    by_contra hzi
    exact hi.not_ge (Finset.le_max' I i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hzi⟩))
  let coeff := fun j : Fin n => ∑ i : Fin n, (z i : ℝ) * μ i j
  have hcoeff : coeff m = (z m : ℝ) := by
    dsimp only [coeff]
    rw [Finset.sum_eq_single m]
    · rw [(hμ m).2.1, mul_one]
    · intro i _ hi
      rcases lt_or_gt_of_ne hi with h | h
      · rw [(hμ i).1 m h, mul_zero]
      · rw [hzero i h, Int.cast_zero, zero_mul]
    · simp
  refine ⟨m, coeff, ?_, ?_⟩
  · rw [hcoeff]
    have hh : (1 : ℤ) ≤ z m ^ 2 := by
      have hpos : 0 < z m ^ 2 := sq_pos_of_ne_zero hm
      omega
    exact_mod_cast hh
  · intro c
    simp_rw [hb, Finset.mul_sum, ← mul_assoc]
    rw [Finset.sum_comm]
    simp_rw [coeff, Finset.sum_mul]

end LllBabaiDag.TopIndexTriangularAdapter
