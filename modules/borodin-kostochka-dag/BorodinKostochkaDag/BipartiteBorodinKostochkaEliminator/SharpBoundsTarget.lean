import BorodinKostochkaDag.Specs

open scoped Classical

namespace BorodinKostochkaDag.BipartiteBorodinKostochkaEliminator


theorem bipartite_bk_ok : BorodinKostochkaDag.Specs.BipartiteBorodinKostochkaEliminatorSpec := by
  intro n D G hD hSide
  obtain ⟨s, hs⟩ := hSide
  have hz : 0 < D - 1 := by omega
  let F : Bool → Fin (D - 1) := fun b => if b then ⟨1, by omega⟩ else ⟨0, hz⟩
  have hF : Function.Injective F := by
    intro a b h
    cases a <;> cases b <;> simp_all [F]
  exact ⟨F ∘ s, fun u v huv he => hs u v huv (hF he)⟩

end BorodinKostochkaDag.BipartiteBorodinKostochkaEliminator
