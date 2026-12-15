import ErdosSosTreesDag.Specs

namespace ErdosSosTreesDag.TreesUpToFourVerticesErdosSosEliminator

open Specs

theorem k_le4_erdos_sos_ok : TreesUpToFourVerticesErdosSosEliminatorSpec := by
  classical
  intro hpath hstar n k G T hk h4 hconn ht hG
  by_cases h : ∀ u, T.degree u ≤ 2
  · exact hpath n k G T hk hconn ht h hG
  · obtain ⟨u, hu⟩ := not_forall.mp h
    have hd := T.degree_lt_card_verts u
    rw [Fintype.card_fin] at hd
    have hdu : T.degree u = k - 1 := by omega
    have huniv : T.IsUniversal u := (T.degree_eq_card_sub_one u).mp (by simpa using hdu)
    exact hstar n k G T hk hconn ht ⟨u, fun v hv => huniv (Ne.symm hv)⟩ hG

#print axioms k_le4_erdos_sos_ok

end ErdosSosTreesDag.TreesUpToFourVerticesErdosSosEliminator
