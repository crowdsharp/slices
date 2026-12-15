import ChvatalDownsetDag.Specs
import Mathlib.Data.Finset.SDiff

open scoped Classical

namespace ChvatalDownsetDag.EmptyAndPrincipalSimplexDownsetEliminator

theorem empty_simplex_chvatal_ok : Specs.EmptyAndPrincipalSimplexDownsetEliminatorSpec := by
  constructor
  · intro n D hn
    exact ⟨⟨0, by omega⟩, by simp⟩
  · intro n S F hn hs hi
    by_cases hempty : F = ∅
    · exact ⟨⟨0, by omega⟩, by simp [hempty]⟩
    obtain ⟨A, hA⟩ := Finset.nonempty_iff_ne_empty.mpr hempty
    obtain ⟨i, his⟩ := hi A hA A hA
    have hiA := (Finset.mem_inter.mp his).1
    have hiS := (Finset.mem_powerset.mp (hs hA)) hiA
    let toStar := fun B : Finset (Fin n) => if i ∈ B then B else S \ B
    refine ⟨i, Finset.card_le_card_of_injOn toStar ?_ ?_⟩
    · intro B hB
      have hBS := Finset.mem_powerset.mp (hs hB)
      by_cases hib : i ∈ B
      · change (if i ∈ B then B else S \ B) ∈ S.powerset.filter (fun A => i ∈ A)
        rw [if_pos hib]
        exact Finset.mem_filter.mpr ⟨hs hB, hib⟩
      · simp [toStar, hib, hiS, Finset.sdiff_subset]
    · intro B hB C hC h
      have hBS := Finset.mem_powerset.mp (hs hB)
      have hCS := Finset.mem_powerset.mp (hs hC)
      by_cases hib : i ∈ B <;> by_cases hic : i ∈ C
      · simpa [toStar, hib, hic] using h
      · have he : B = S \ C := by simpa [toStar, hib, hic] using h
        obtain ⟨j, hj⟩ := hi B hB C hC
        rw [he] at hj
        exact ((Finset.mem_sdiff.mp (Finset.mem_inter.mp hj).1).2 (Finset.mem_inter.mp hj).2).elim
      · have he : C = S \ B := by simpa [toStar, hib, hic] using h.symm
        obtain ⟨j, hj⟩ := hi C hC B hB
        rw [he] at hj
        exact ((Finset.mem_sdiff.mp (Finset.mem_inter.mp hj).1).2 (Finset.mem_inter.mp hj).2).elim
      · have he : S \ B = S \ C := by simpa [toStar, hib, hic] using h
        have restore (E : Finset (Fin n)) (hES : E ⊆ S) : S \ (S \ E) = E := by
          ext j
          simp only [Finset.mem_sdiff]
          constructor
          · rintro ⟨hj, hnot⟩
            exact Classical.not_not.mp fun hne => hnot ⟨hj, hne⟩
          · intro hj
            exact ⟨hES hj, fun hnot => hnot.2 hj⟩
        rw [← restore B hBS, ← restore C hCS, he]

#print axioms empty_simplex_chvatal_ok

end ChvatalDownsetDag.EmptyAndPrincipalSimplexDownsetEliminator
