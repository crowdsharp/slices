import GallaiMilgramPathDag.Specs

open scoped Classical

namespace GallaiMilgramPathDag.SingleVertexGallaiMilgramEliminator


theorem single_vertex_gm_ok : GallaiMilgramPathDag.Specs.SingleVertexGallaiMilgramEliminatorSpec := by
  intro arc alpha bound
  have ha : 1 ≤ alpha := by
    simpa using bound Finset.univ (fun u _ v _ h => (h (Subsingleton.elim u v)).elim)
  let len : Fin 1 → ℕ := fun _ => 0
  let p (r : Fin 1) (_ : Fin (len r + 1)) : Fin 1 := r
  refine ⟨1, len, p, ha, ?_, ?_, ?_⟩
  · intro r i j _
    exact Subsingleton.elim (α := Fin 1) i j
  · intro r j
    exact Fin.elim0 j
  · intro v
    refine ⟨⟨v, 0⟩, rfl, ?_⟩
    rintro ⟨r, j⟩ hr
    change r = v at hr
    subst r
    have hj : j = 0 := Subsingleton.elim (α := Fin 1) _ _
    rw [hj]

end GallaiMilgramPathDag.SingleVertexGallaiMilgramEliminator
