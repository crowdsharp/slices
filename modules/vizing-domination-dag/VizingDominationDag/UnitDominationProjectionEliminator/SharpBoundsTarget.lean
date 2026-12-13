import VizingDominationDag.Specs

open scoped Classical

namespace VizingDominationDag.UnitDominationProjectionEliminator

private theorem projectSecond (m n : ℕ) (G : Fin m → Fin m → Bool) (H : Fin n → Fin n → Bool)
    (kG kH : ℕ) (D : Finset (Fin m × Fin n)) (hG1 : kG ≤ 1)
    (hG : Specs.IsDomLowerBound m G kG) (hH : Specs.IsDomLowerBound n H kH)
    (hD : Specs.DominatesBox m n G H D) : kG*kH ≤ D.card := by
  classical
  by_cases hm : 0 < m
  · let u : Fin m := ⟨0,hm⟩
    let E := D.image Prod.snd
    have memProj (i : Fin m) (v : Fin n) (h : (i,v) ∈ D) : v ∈ E :=
      Finset.mem_image.mpr ⟨(i,v),h,rfl⟩
    have hE := hH E (by
      intro v
      rcases hD u v with h | ⟨i,hi,_⟩ | ⟨j,hj,he⟩
      · exact Or.inl (memProj u v h)
      · exact Or.inl (memProj i v hi)
      · exact Or.inr ⟨j,memProj u j hj,he⟩)
    have hcard : E.card ≤ D.card := Finset.card_image_le
    have hmul : kG*kH ≤ kH := by simpa only [Nat.one_mul] using Nat.mul_le_mul_right kH hG1
    exact Nat.le_trans hmul (Nat.le_trans hE hcard)
  · have hzero := hG ∅ (fun u => (by have := u.isLt; omega : False).elim)
    have hk : kG = 0 := by simpa using hzero
    simp [hk]
theorem unit_domination_vizing_ok : VizingDominationDag.Specs.UnitDominationProjectionEliminatorSpec := by
  intro m n G H kG kH D hsmall hG hH hD
  rcases hsmall with hG1 | hH1
  · exact projectSecond m n G H kG kH D hG1 hG hH hD
  · classical
    let E := D.image Prod.swap
    have memSwap (u : Fin m) (v : Fin n) (h : (u,v) ∈ D) : (v,u) ∈ E :=
      Finset.mem_image.mpr ⟨(u,v),h,rfl⟩
    have hE : Specs.DominatesBox n m H G E := by
      intro v u
      rcases hD u v with h | ⟨u', hm, he⟩ | ⟨v', hm, he⟩
      · exact Or.inl (memSwap u v h)
      · exact Or.inr (Or.inr ⟨u',memSwap u' v hm,he⟩)
      · exact Or.inr (Or.inl ⟨v',memSwap u v' hm,he⟩)
    have hs := projectSecond n m H G kH kG E hH1 hH hG hE
    rw [Nat.mul_comm] at hs
    simpa [E, Finset.card_image_of_injective D Prod.swap_injective] using hs

end VizingDominationDag.UnitDominationProjectionEliminator
