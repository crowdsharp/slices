import ExpanderMixingDag.Specs
import Mathlib.Data.Fintype.BigOperators

open scoped Classical

namespace ExpanderMixingDag.EdgeCountFilterAdapter


theorem edge_count_filter_ok : ExpanderMixingDag.Specs.EdgeCountFilterAdapterSpec := by
  classical
  intro n adj S T
  let w : Fin n × Fin n → ℝ := fun p => if adj p.1 p.2 = true then 1 else 0
  unfold Specs.doubleIndEdges
  calc
    _ = ∑ p ∈ S ×ˢ T, w p := by
      rw [show (∑ p ∈ S ×ˢ T, w p) =
          ∑ p ∈ (S ×ˢ T).filter (fun p => adj p.1 p.2 = true), (1 : ℝ) by
        rw [Finset.sum_filter]]
      simp
    _ = ∑ p : Fin n × Fin n, if p ∈ S ×ˢ T then w p else 0 := by
      rw [← Finset.sum_filter (fun p : Fin n × Fin n => p ∈ S ×ˢ T) w,
        Finset.filter_mem_eq_inter, Finset.univ_inter]
    _ = _ := by
      rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro u _
      apply Finset.sum_congr rfl
      intro v _
      by_cases hu : u ∈ S <;> by_cases hv : v ∈ T <;> simp [w, hu, hv]

end ExpanderMixingDag.EdgeCountFilterAdapter
