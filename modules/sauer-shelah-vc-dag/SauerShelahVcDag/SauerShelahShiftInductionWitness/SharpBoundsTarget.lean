import SauerShelahVcDag.Specs
import Mathlib.Combinatorics.SetFamily.Shatter
import Mathlib.Algebra.Order.BigOperators.Group.Finset

open scoped Classical

namespace SauerShelahVcDag.SauerShelahShiftInductionWitness


theorem sauer_shelah_shift_ok : SauerShelahVcDag.Specs.SauerShelahShiftInductionWitnessSpec := by
  classical
  intro n d F hno
  have hvc : F.vcDim ≤ d := by
    apply Finset.sup_le_iff.mpr
    intro S hS
    by_contra! hcard
    obtain ⟨T, hTS, hT⟩ := Finset.exists_subset_card_eq (show d + 1 ≤ S.card by omega)
    have ht := (Finset.mem_shatterer.mp hS).mono_right hTS
    exact hno ⟨T, hT, fun U hU => by simpa only [Finset.inter_comm] using ht hU⟩
  refine (Finset.card_le_card_shatterer F).trans (Finset.card_shatterer_le_sum_vcDim.trans ?_)
  rw [Fintype.card_fin]
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro k hk
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le ((Finset.mem_Iic.mp hk).trans hvc))
  · exact fun _ _ _ => Nat.zero_le _

end SauerShelahVcDag.SauerShelahShiftInductionWitness
