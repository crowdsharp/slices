import SauerShelahVcDag.Specs
import Mathlib.Combinatorics.SetFamily.Shatter
import Mathlib.Algebra.Order.BigOperators.Group.Finset

open scoped Classical

namespace SauerShelahVcDag.ZeroVcDimAtMostOneSetEliminator


theorem zero_vc_dim_one_ok : SauerShelahVcDag.Specs.ZeroVcDimAtMostOneSetEliminatorSpec := by
  classical
  intro n F hno
  have hvc : F.vcDim ≤ 0 := by
    apply Finset.sup_le_iff.mpr
    intro S hS
    by_contra! hcard
    obtain ⟨T, hTS, hT⟩ := Finset.exists_subset_card_eq (show 1 ≤ S.card by omega)
    have ht := (Finset.mem_shatterer.mp hS).mono_right hTS
    exact hno ⟨T, hT, fun U hU => by simpa only [Finset.inter_comm] using ht hU⟩
  have h := (Finset.card_le_card_shatterer F).trans Finset.card_shatterer_le_sum_vcDim
  simpa [Nat.le_zero.mp hvc] using h

end SauerShelahVcDag.ZeroVcDimAtMostOneSetEliminator
