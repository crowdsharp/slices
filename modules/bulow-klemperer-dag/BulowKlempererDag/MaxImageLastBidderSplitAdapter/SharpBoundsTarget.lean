import BulowKlempererDag.Specs
import Mathlib.Data.Finset.Max

namespace BulowKlempererDag.MaxImageLastBidderSplitAdapter

theorem max_image_last_bidder_split_ok : Specs.MaxImageLastBidderSplitAdapterSpec := by
  intro N m hN φ prof
  apply le_antisymm
  · apply Finset.max'_le
    intro y hy
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hy
    refine Fin.lastCases ?_ (fun j => ?_) i
    · exact le_max_right _ _
    · exact (Finset.le_max' (Finset.univ.image (fun i : Fin N => φ (prof i.castSucc))) _
        (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩)).trans (le_max_left _ _)
  · apply max_le
    · apply Finset.max'_le
      intro y hy
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hy
      exact Finset.le_max' (Finset.univ.image (fun j : Fin (N + 1) => φ (prof j))) _
        (Finset.mem_image.mpr ⟨i.castSucc, Finset.mem_univ _, rfl⟩)
    · exact Finset.le_max' (Finset.univ.image (fun j : Fin (N + 1) => φ (prof j))) _
        (Finset.mem_image.mpr ⟨Fin.last N, Finset.mem_univ _, rfl⟩)

#print axioms max_image_last_bidder_split_ok

end BulowKlempererDag.MaxImageLastBidderSplitAdapter
