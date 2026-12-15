import ErdosTuranBasesDag.Specs
import Mathlib.Data.Finset.Prod
import Mathlib.Order.Interval.Finset.Nat

namespace ErdosTuranBasesDag.SquareRootCountingGrowthFloorWitness

open Specs

theorem sqrt_growth_bases_ok : SquareRootCountingGrowthFloorWitnessSpec := by
  intro A N₀ N h
  let S := (Finset.range (N + 1)).filter (fun a => A a = true)
  let T := (S ×ˢ S).image (fun p => p.1 + p.2)
  have hsub : Finset.Icc N₀ N ⊆ T := by
    intro n hn
    obtain ⟨hlo, hhi⟩ := Finset.mem_Icc.mp hn
    obtain ⟨a, ha⟩ := Finset.card_pos.mp (h n hlo hhi)
    obtain ⟨har, haA, hbA⟩ := Finset.mem_filter.mp ha
    have ha₀ := Finset.mem_range.mp har
    refine Finset.mem_image.mpr ⟨(a, n-a), Finset.mem_product.mpr ⟨?_, ?_⟩, by omega⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), haA⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hbA⟩
  simpa [T, Nat.card_Icc, Finset.card_product, pow_two] using
    (Finset.card_le_card hsub).trans Finset.card_image_le

#print axioms sqrt_growth_bases_ok

end ErdosTuranBasesDag.SquareRootCountingGrowthFloorWitness
