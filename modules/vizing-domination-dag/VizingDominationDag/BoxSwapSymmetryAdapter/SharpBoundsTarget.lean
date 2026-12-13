import VizingDominationDag.Specs

open scoped Classical

namespace VizingDominationDag.BoxSwapSymmetryAdapter


theorem box_swap_symmetry_vizing_ok : VizingDominationDag.Specs.BoxSwapSymmetryAdapterSpec := by
  intro m n G H D hD
  classical
  have memSwap (u : Fin m) (v : Fin n) (h : (u,v) ∈ D) :
      (v,u) ∈ D.image Prod.swap := Finset.mem_image.mpr ⟨(u,v),h,rfl⟩
  refine ⟨?_, Finset.card_image_of_injective D Prod.swap_injective⟩
  intro v u
  rcases hD u v with h | ⟨u', hm, he⟩ | ⟨v', hm, he⟩
  · exact Or.inl (memSwap u v h)
  · exact Or.inr (Or.inr ⟨u',memSwap u' v hm,he⟩)
  · exact Or.inr (Or.inl ⟨v',memSwap u v' hm,he⟩)

end VizingDominationDag.BoxSwapSymmetryAdapter
