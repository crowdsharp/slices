import W11OddCycleMaxcutC3Dag.Specs
import Mathlib.Algebra.Order.BigOperators.Group.Finset

open scoped Classical

namespace W11OddCycleMaxcutC3Dag.ZeroTermPlusBoundedSummandsSumCapAdapter


theorem zero_plus_unit_cap_ok : W11OddCycleMaxcutC3Dag.Specs.ZeroTermPlusBoundedSummandsSumCapAdapterSpec := by
  intro g hbound hex
  obtain ⟨j, hj, hz⟩ := hex
  let t := (Finset.range 3).erase j
  have hsplit := Finset.sum_erase_add (Finset.range 3) g hj
  have hcard : t.card = 2 := by
    change ((Finset.range 3).erase j).card = 2
    rw [Finset.card_erase_of_mem hj, Finset.card_range]
  calc
    (∑ k ∈ Finset.range 3, g k) = ∑ k ∈ t, g k := by simpa [hz] using hsplit.symm
    _ ≤ ∑ k ∈ t, (1 : ℝ) :=
      Finset.sum_le_sum (fun k hk => hbound k (Finset.mem_of_mem_erase hk))
    _ = 2 := by simp [hcard, nsmul_eq_mul]

end W11OddCycleMaxcutC3Dag.ZeroTermPlusBoundedSummandsSumCapAdapter
