import ErdosTuranBasesDag.Specs

open scoped Classical

namespace ErdosTuranBasesDag.UpToOneRepresentationUnconditionalEliminator


theorem b_le1_erdos_turan_bases_ok : ErdosTuranBasesDag.Specs.UpToOneRepresentationUnconditionalEliminatorSpec := by
  intro A ⟨N₀, hA⟩ B hB
  obtain ⟨a, _, ha, _, _⟩ := hA N₀ le_rfl
  obtain ⟨c, d, hc, hd, hcd⟩ := hA (max N₀ (2 * a + 1)) (le_max_left _ _)
  have hDiff : c ≠ a ∨ d ≠ a := by
    by_contra! h
    have hm : 2 * a + 1 ≤ max N₀ (2 * a + 1) := le_max_right _ _
    omega
  obtain ⟨b, hb, hab⟩ : ∃ b, A b = true ∧ a ≠ b := by
    rcases hDiff with h | h
    · exact ⟨c, hc, h.symm⟩
    · exact ⟨d, hd, h.symm⟩
  refine ⟨a + b, hB.trans_lt ?_⟩
  unfold Specs.repCount2
  apply Finset.one_lt_card.mpr
  refine ⟨a, ?_, b, ?_, hab⟩
  · simp [ha, hb, show a < a + b + 1 by omega]
  · have hs : a + b - b = a := by omega
    simp [ha, hb, hs, show b < a + b + 1 by omega]

end ErdosTuranBasesDag.UpToOneRepresentationUnconditionalEliminator
