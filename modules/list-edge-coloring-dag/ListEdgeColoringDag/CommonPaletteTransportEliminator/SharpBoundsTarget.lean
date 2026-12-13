import ListEdgeColoringDag.Specs
import Mathlib.Data.Fintype.EquivFin

open scoped Classical

namespace ListEdgeColoringDag.CommonPaletteTransportEliminator


theorem common_palette_list_edge_ok : ListEdgeColoringDag.Specs.CommonPaletteTransportEliminatorSpec := by
  intro n K adj L S hK hS hcolor
  obtain ⟨c, hc, hd⟩ := hcolor
  let e := S.equivFin.symm
  let f : ℕ → ℕ := fun i =>
    if h : i < S.card then (e ⟨i, h⟩).val else 0
  have hm (i : ℕ) (hi : i < K) : f i ∈ S := by
    rw [show f i = (e ⟨i, hi.trans_le hK⟩).val by simp [f, hi.trans_le hK]]
    exact (e ⟨i, hi.trans_le hK⟩).property
  have hinj (i j : ℕ) (hi : i < K) (hj : j < K) (he : f i = f j) : i = j := by
    have hij : e ⟨i, hi.trans_le hK⟩ = e ⟨j, hj.trans_le hK⟩ := by
      apply Subtype.ext
      simpa [f, hi.trans_le hK, hj.trans_le hK] using he
    exact congrArg Fin.val (e.injective hij)
  refine ⟨fun u v => f (c u v), ?_, ?_⟩
  · intro u v h
    exact ⟨congrArg f (hc u v h).1, hS u v h (hm _ (hc u v h).2)⟩
  · intro u v w hv hw hne he
    exact hd u v w hv hw hne (hinj _ _ (hc u v hv).2 (hc u w hw).2 he)

end ListEdgeColoringDag.CommonPaletteTransportEliminator
