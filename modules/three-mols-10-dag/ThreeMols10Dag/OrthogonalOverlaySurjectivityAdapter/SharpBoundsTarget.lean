import ThreeMols10Dag.Specs
import Mathlib.Data.Fintype.Card

open scoped Classical

namespace ThreeMols10Dag.OrthogonalOverlaySurjectivityAdapter


theorem orthogonal_overlay_surj_10_ok : ThreeMols10Dag.Specs.OrthogonalOverlaySurjectivityAdapterSpec := by
  intro A B h u v
  have hs : Function.Surjective (fun p : Fin 10 × Fin 10 => (A p.1 p.2,B p.1 p.2)) :=
    Finite.injective_iff_surjective.mp h
  obtain ⟨⟨i,j⟩, hp⟩ := hs (u,v)
  exact ⟨i,j,congrArg Prod.fst hp,congrArg Prod.snd hp⟩

end ThreeMols10Dag.OrthogonalOverlaySurjectivityAdapter
