import ZarankiewiczBipartiteDag.Specs

open scoped Classical

namespace ZarankiewiczBipartiteDag.ZeroPaddedSubmatrixKssFreeAdapter


theorem zero_padded_zarankiewicz_ok : ZarankiewiczBipartiteDag.Specs.ZeroPaddedSubmatrixKssFreeAdapterSpec := by
  intro m n s M₀ hmn hfree
  classical
  let M (i j : Fin n) : Bool :=
    if h : i.val < m ∧ j.val < m then M₀ ⟨i.val,h.1⟩ ⟨j.val,h.2⟩ else false
  have bounds (i j : Fin n) (h : M i j = true) : i.val < m ∧ j.val < m := by
    by_contra hs
    simp [M,hs] at h
  refine ⟨M, ?_, ?_⟩
  · rintro ⟨A,B,hA,hB,hedge⟩
    by_cases hz : s = 0
    · exact hfree ⟨∅,∅,by simp [hz],by simp [hz],by simp⟩
    obtain ⟨a,ha⟩ := Finset.card_pos.mp (show 0 < A.card by omega)
    obtain ⟨b,hb⟩ := Finset.card_pos.mp (show 0 < B.card by omega)
    have hAm (i : ↥A) : i.val.val < m := (bounds i.val b (hedge _ i.property b hb)).1
    have hBm (j : ↥B) : j.val.val < m := (bounds a j.val (hedge a ha _ j.property)).2
    let ea : ↥A ↪ Fin m := ⟨fun i => ⟨i.val.val,hAm i⟩,
      fun x y e => Subtype.ext (Fin.ext (congrArg (fun i : Fin m => i.val) e))⟩
    let eb : ↥B ↪ Fin m := ⟨fun j => ⟨j.val.val,hBm j⟩,
      fun x y e => Subtype.ext (Fin.ext (congrArg (fun i : Fin m => i.val) e))⟩
    refine hfree ⟨A.attach.map ea,B.attach.map eb,by simpa,by simpa,?_⟩
    intro i hi j hj
    obtain ⟨u,_,rfl⟩ := Finset.mem_map.mp hi
    obtain ⟨v,_,rfl⟩ := Finset.mem_map.mp hj
    have he := hedge u.val u.property v.val v.property
    change M₀ ⟨u.val.val,hAm u⟩ ⟨v.val.val,hBm v⟩ = true
    simpa [M,hAm u,hBm v] using he
  · let W₀ := Finset.univ.filter (fun p : Fin m × Fin m => M₀ p.1 p.2 = true)
    let W := Finset.univ.filter (fun p : Fin n × Fin n => M p.1 p.2 = true)
    let lift (p : Fin m × Fin m) : Fin n × Fin n := (p.1.castLE hmn,p.2.castLE hmn)
    have hl : Function.Injective lift := fun p q e =>
      Prod.ext ((Fin.castLE_injective hmn) (congrArg (fun p : Fin n × Fin n => p.1) e))
        ((Fin.castLE_injective hmn) (congrArg (fun p : Fin n × Fin n => p.2) e))
    have he : W₀.image lift = W := by
      ext p
      simp only [W₀,W,Finset.mem_image,Finset.mem_filter,Finset.mem_univ,true_and]
      constructor
      · rintro ⟨q,hq,rfl⟩
        have h1 := q.1.isLt
        have h2 := q.2.isLt
        simpa [lift,M,h1,h2] using hq
      · intro hp
        have hb := bounds _ _ hp
        refine ⟨(⟨p.1.val,hb.1⟩,⟨p.2.val,hb.2⟩), ?_, ?_⟩
        · simpa [M,hb] using hp
        · exact Prod.ext (Fin.ext rfl) (Fin.ext rfl)
    change W.card = W₀.card
    rw [← he, Finset.card_image_of_injective _ hl]

end ZarankiewiczBipartiteDag.ZeroPaddedSubmatrixKssFreeAdapter
