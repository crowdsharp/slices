import LoeblKomlosSosDag.Specs

open scoped Classical

namespace LoeblKomlosSosDag.SmallTreesTwoAndThreeLksEliminator


theorem k23_trees_lks_ok : LoeblKomlosSosDag.Specs.SmallTreesTwoAndThreeLksEliminatorSpec := by
  intro hstar n k G T hn h₂ h₃ hT he hG
  apply hstar n k G T hn h₂ hT he _ hG
  letI : Nontrivial (Fin k) :=
    ⟨⟨⟨0, by omega⟩, ⟨1, by omega⟩, fun h => by cases h⟩⟩
  have hneigh := hT.preconnected.exists_adj_of_nontrivial
  let u : Fin k := ⟨0, by omega⟩
  obtain ⟨v, huv⟩ := hneigh u
  by_cases hu : ∀ x, x ≠ u → T.Adj u x
  · exact ⟨u, hu⟩
  by_cases hv : ∀ x, x ≠ v → T.Adj v x
  · exact ⟨v, hv⟩
  push_neg at hu hv
  obtain ⟨w, hwu, huw⟩ := hu
  obtain ⟨z, hzv, hvz⟩ := hv
  have hwv : w ≠ v := fun h => huw (h ▸ huv)
  have hzu : z ≠ u := fun h => hvz (h ▸ huv.symm)
  have huv' : u.val ≠ v.val := fun h => huv.ne (Fin.ext h)
  have hwu' : w.val ≠ u.val := fun h => hwu (Fin.ext h)
  have hwv' : w.val ≠ v.val := fun h => hwv (Fin.ext h)
  have hzu' : z.val ≠ u.val := fun h => hzu (Fin.ext h)
  have hzv' : z.val ≠ v.val := fun h => hzv (Fin.ext h)
  have hzw : z = w := Fin.ext (by omega)
  obtain ⟨x, hwx⟩ := hneigh w
  have hxw' : x.val ≠ w.val := fun h => hwx.ne (Fin.ext h).symm
  have hx : x.val = u.val ∨ x.val = v.val := by omega
  rcases hx with hx | hx
  · exact False.elim (huw ((Fin.ext hx : x = u) ▸ hwx.symm))
  · exact False.elim (hvz (hzw.symm ▸ ((Fin.ext hx : x = v) ▸ hwx.symm)))

end LoeblKomlosSosDag.SmallTreesTwoAndThreeLksEliminator
