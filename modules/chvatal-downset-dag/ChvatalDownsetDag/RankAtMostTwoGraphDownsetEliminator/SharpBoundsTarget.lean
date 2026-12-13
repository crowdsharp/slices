import ChvatalDownsetDag.Specs

open scoped Classical

namespace ChvatalDownsetDag.RankAtMostTwoGraphDownsetEliminator

private theorem meet_pair_left {α : Type*} [DecidableEq α] {a b : α} {A : Finset α}
    (h : ∃ i ∈ ({a, b} : Finset α), i ∈ A) : a ∈ A ∨ b ∈ A := by
  obtain ⟨i, hi, hm⟩ := h
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl
  · exact Or.inl hm
  · exact Or.inr hm
theorem rank2_graph_chvatal_ok : ChvatalDownsetDag.Specs.RankAtMostTwoGraphDownsetEliminatorSpec := by
  classical
  intro n D F hn hdown hrank hsub hinter
  let star := fun i : Fin n => D.filter fun A => i ∈ A
  by_cases hF : F.Nonempty
  · by_cases hcommon : ∃ i : Fin n, ∀ A ∈ F, i ∈ A
    · obtain ⟨i, hi⟩ := hcommon
      exact ⟨i, Finset.card_le_card fun A hA => Finset.mem_filter.mpr ⟨hsub hA, hi A hA⟩⟩
    · have missing (i : Fin n) : ∃ A ∈ F, i ∉ A := by
        by_contra! h
        exact hcommon ⟨i, h⟩
      have meet (A B : Finset (Fin n)) (hA : A ∈ F) (hB : B ∈ F) :
          ∃ i ∈ A, i ∈ B := by
        obtain ⟨i, hi⟩ := hinter A hA B hB
        exact ⟨i, (Finset.mem_inter.mp hi).1, (Finset.mem_inter.mp hi).2⟩
      have pair (A : Finset (Fin n)) (hA : A ∈ F) {i j : Fin n}
          (hi : i ∈ A) (hj : j ∈ A) (hne : i ≠ j) : A = {i, j} := by
        symm
        apply Finset.eq_of_subset_of_card_le (Finset.insert_subset_iff.mpr
          ⟨hi, Finset.singleton_subset_iff.mpr hj⟩)
        rw [Finset.card_pair hne]
        exact hrank A (hsub hA)
      obtain ⟨A, hA⟩ := hF
      obtain ⟨a, ha, _⟩ := meet A A hA hA
      obtain ⟨B, hB, haB⟩ := missing a
      obtain ⟨b, hb, hbB⟩ := meet A B hA hB
      have hab : a ≠ b := fun h => haB (h ▸ hbB)
      have hAp := pair A hA ha hb hab
      obtain ⟨C, hC, hbC⟩ := missing b
      have haC : a ∈ C := (meet_pair_left (hAp ▸ meet A C hA hC)).resolve_right hbC
      obtain ⟨c, hcB, hcC⟩ := meet B C hB hC
      have hac : a ≠ c := fun h => haB (h ▸ hcB)
      have hbc : b ≠ c := fun h => hbC (h ▸ hcC)
      have hBp := pair B hB hbB hcB hbc
      have hCp := pair C hC haC hcC hac
      have hF3 : F.card ≤ 3 := by
        apply le_trans (Finset.card_le_card (t := {A, B, C}) ?_) Finset.card_le_three
        intro E hE
        have hEA : a ∈ E ∨ b ∈ E := meet_pair_left (hAp ▸ meet A E hA hE)
        have hEB : b ∈ E ∨ c ∈ E := meet_pair_left (hBp ▸ meet B E hB hE)
        have hEC : a ∈ E ∨ c ∈ E := meet_pair_left (hCp ▸ meet C E hC hE)
        simp only [Finset.mem_insert, Finset.mem_singleton]
        rcases hEA with haE | hbE
        · rcases hEB with hbE | hcE
          · exact Or.inl ((pair E hE haE hbE hab).trans hAp.symm)
          · exact Or.inr (Or.inr ((pair E hE haE hcE hac).trans hCp.symm))
        · rcases hEC with haE | hcE
          · exact Or.inl ((pair E hE haE hbE hab).trans hAp.symm)
          · exact Or.inr (Or.inl ((pair E hE hbE hcE hbc).trans hBp.symm))
      have hsingle : ({a} : Finset (Fin n)) ∈ star a :=
        Finset.mem_filter.mpr ⟨hdown A (hsub hA) _ (Finset.singleton_subset_iff.mpr ha), by simp⟩
      have hAs : A ∈ star a := Finset.mem_filter.mpr ⟨hsub hA, ha⟩
      have hCs : C ∈ star a := Finset.mem_filter.mpr ⟨hsub hC, haC⟩
      have hAC : A ≠ C := fun h => hbC (h ▸ hb)
      have hnot : ({a} : Finset (Fin n)) ∉ ({A, C} : Finset (Finset (Fin n))) := by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨fun e => hab (Finset.mem_singleton.mp (e ▸ hb)).symm,
          fun e => hac (Finset.mem_singleton.mp (e ▸ hcC)).symm⟩
      have hstar : 3 ≤ (star a).card := by
        have hh := Finset.card_le_card (s := {({a} : Finset (Fin n)), A, C})
          (Finset.insert_subset_iff.mpr ⟨hsingle,
            Finset.insert_subset_iff.mpr ⟨hAs, Finset.singleton_subset_iff.mpr hCs⟩⟩)
        rwa [Finset.card_insert_of_notMem hnot, Finset.card_pair hAC] at hh
      exact ⟨a, hF3.trans hstar⟩
  · exact ⟨⟨0, hn⟩, by simp [Finset.not_nonempty_iff_eq_empty.mp hF]⟩

end ChvatalDownsetDag.RankAtMostTwoGraphDownsetEliminator
