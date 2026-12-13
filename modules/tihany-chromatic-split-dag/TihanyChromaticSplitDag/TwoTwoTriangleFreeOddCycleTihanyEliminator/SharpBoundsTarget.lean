import TihanyChromaticSplitDag.Specs

open scoped Classical

namespace TihanyChromaticSplitDag.TwoTwoTriangleFreeOddCycleTihanyEliminator
open TihanyChromaticSplitDag.Specs

private def DisjointEdges : Prop :=
  ∀ (n : ℕ) (adj : Fin n → Fin n → Bool),
    (∀ u : Fin n, adj u u = false) →
    (∀ u v : Fin n, adj u v = adj v u) →
    (¬ ∃ a b c : Fin n, a ≠ b ∧ b ≠ c ∧ a ≠ c ∧ adj a b = true ∧ adj b c = true ∧ adj a c = true) →
    (¬ ∃ col : Fin n → Bool, ∀ u v : Fin n, adj u v = true → col u ≠ col v) →
    ∃ a b c d : Fin n,
      a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
      adj a b = true ∧ adj c d = true

private theorem disjoint_edges : DisjointEdges := by
  intro n adj hloop hsym htriangle hcolor
  by_contra hno
  have loop_ne (a b) (h : adj a b = true) : a ≠ b := by
    rintro rfl
    simp [hloop] at h
  have meet (a b c d) (hab : adj a b = true) (hcd : adj c d = true) :
      a=c ∨ a=d ∨ b=c ∨ b=d := by
    by_contra! h
    exact hno ⟨a,b,c,d,loop_ne a b hab,h.1,h.2.1,h.2.2.1,h.2.2.2,loop_ne c d hcd,hab,hcd⟩
  have notstar (a : Fin n) : ∃ c d : Fin n, adj c d = true ∧ c ≠ a ∧ d ≠ a := by
    by_contra! h
    apply hcolor
    refine ⟨fun v => decide (v=a), ?_⟩
    intro c d hcd he
    have hh := loop_ne c d hcd
    by_cases hc : c = a
    · have hd : d ≠ a := fun h => hh (hc.trans h.symm)
      simp [hc,hd] at he
    · have hd : d = a := h c d hcd hc
      simp [hc,hd] at he
  obtain ⟨a,b,hab⟩ : ∃ a b, adj a b = true := by
    by_contra! h
    exact hcolor ⟨fun _ => false, fun a b hab => (h a b hab).elim⟩
  have habne := loop_ne a b hab
  obtain ⟨u,v,huv,hua,hva⟩ := notstar a
  have hbuv : b=u ∨ b=v := by
    rcases meet a b u v hab huv with h | h | h | h
    · exact (hua h.symm).elim
    · exact (hva h.symm).elim
    · exact Or.inl h
    · exact Or.inr h
  obtain ⟨c,hbc,hca,hcb⟩ : ∃ c, adj b c = true ∧ c ≠ a ∧ c ≠ b := by
    rcases hbuv with h | h
    · exact ⟨v,by rw [h]; exact huv,hva,fun he => loop_ne u v huv (h.symm.trans he.symm)⟩
    · exact ⟨u,by rw [h]; exact (hsym v u).trans huv,hua,fun he => loop_ne u v huv (he.trans h)⟩
  obtain ⟨x,y,hxy,hxb,hyb⟩ := notstar b
  have haxy : a=x ∨ a=y := by
    rcases meet a b x y hab hxy with h | h | h | h
    · exact Or.inl h
    · exact Or.inr h
    · exact (hxb h.symm).elim
    · exact (hyb h.symm).elim
  obtain ⟨d,had,hdb⟩ : ∃ d, adj a d = true ∧ d ≠ b := by
    rcases haxy with h | h
    · exact ⟨y,by rw [h]; exact hxy,hyb⟩
    · exact ⟨x,by rw [h]; exact (hsym y x).trans hxy,hxb⟩
  have hdc : d=c := by
    rcases meet a d b c had hbc with h | h | h | h
    · exact (habne h).elim
    · exact (hca h.symm).elim
    · exact (hdb h).elim
    · exact h
  exact htriangle ⟨a,b,c,habne,hcb.symm,hca.symm,hab,hbc,hdc ▸ had⟩

theorem s2_t2_triangle_free_tihany_ok : TihanyChromaticSplitDag.Specs.TwoTwoTriangleFreeOddCycleTihanyEliminatorSpec := by
  intro n adj hloop hsym hclique hchrom
  have htriangle :
      ¬ ∃ a b c : Fin n, a ≠ b ∧ b ≠ c ∧ a ≠ c ∧ adj a b = true ∧
        adj b c = true ∧ adj a c = true := by
    rintro ⟨a,b,c,hab,hbc,hac,habA,hbcA,hacA⟩
    apply hclique
    refine ⟨{a,b,c}, by simp [Finset.card_insert_of_notMem, hab, hbc, hac], ?_⟩
    have hbaA : adj b a = true := (hsym b a).trans habA
    have hcbA : adj c b = true := (hsym c b).trans hbcA
    have hcaA : adj c a = true := (hsym c a).trans hacA
    intro u hu v hv huv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
    rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;> simp_all
  have hcolor : ¬ ∃ col : Fin n → Bool, ∀ u v, adj u v = true → col u ≠ col v := by
    rintro ⟨col, hc⟩
    let color (v : Fin n) : Fin (3 - 1) := if col v then 1 else 0
    obtain ⟨u, _, v, _, _, huv, heq⟩ := hchrom color
    apply hc u v huv
    cases hU : col u <;> cases hV : col v <;> simp_all [color]
  obtain ⟨a,b,c,d,hab,hac,had,hbc,hbd,hcd,he₁,he₂⟩ := disjoint_edges n adj hloop hsym htriangle hcolor
  let : Subsingleton (Fin (2 - 1)) := inferInstanceAs (Subsingleton (Fin 1))
  refine ⟨{a,b}, ?_, ?_⟩
  · intro col
    exact ⟨a, by simp, b, by simp, hab, he₁, Subsingleton.elim (col a) (col b)⟩
  · intro col
    exact ⟨c, by simp [hac.symm, hbc.symm], d, by simp [had.symm, hbd.symm],
      hcd, he₂, Subsingleton.elim (col c) (col d)⟩

end TihanyChromaticSplitDag.TwoTwoTriangleFreeOddCycleTihanyEliminator
