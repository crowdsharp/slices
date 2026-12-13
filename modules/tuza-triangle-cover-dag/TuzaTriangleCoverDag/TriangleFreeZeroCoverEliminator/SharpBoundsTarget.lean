import TuzaTriangleCoverDag.Specs

open scoped Classical

namespace TuzaTriangleCoverDag.TriangleFreeZeroCoverEliminator


theorem triangle_free_tuza_ok : TuzaTriangleCoverDag.Specs.TriangleFreeZeroCoverEliminatorSpec := by
  intro n adj hfree
  refine ⟨∅, ∅, ⟨?_, ?_⟩, ⟨?_, ?_⟩, by simp⟩
  · simp
  · simp
  · simp
  · intro a b c ha hb hab hbc hac
    exact (hfree a b c ha hb ⟨hab, hbc, hac⟩).elim

end TuzaTriangleCoverDag.TriangleFreeZeroCoverEliminator
