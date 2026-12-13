import ChvatalDownsetDag.Specs
import Mathlib.Data.Finset.SDiff
import Mathlib.Tactic.Push

open scoped Classical

namespace ChvatalDownsetDag.SmallDimUpToThreeChvatalWitness

-- The full-simplex argument is from CrowdSharp module record 3571.
private theorem empty_simplex_chvatal_ok : Specs.EmptyAndPrincipalSimplexDownsetEliminatorSpec := by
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
        rw [ite_eq_left hib]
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

theorem small_dim3_chvatal_ok : Specs.SmallDimUpToThreeChvatalWitnessSpec := by
  classical
  intro n D F hn hn3 hD hsub hF
  by_cases hlarge : ∃ A ∈ D, 3 ≤ A.card
  · obtain ⟨A, hA, hcA⟩ := hlarge
    have hcap : A.card ≤ n := by simpa using Finset.card_le_univ A
    have hAuniv : A = Finset.univ := Finset.eq_univ_of_card _ (by simp; omega)
    have heq : D = (Finset.univ : Finset (Fin n)).powerset := by
      ext B
      rw [Finset.mem_powerset]
      exact ⟨fun _ => Finset.subset_univ _, fun hB => hD A hA B (hAuniv.symm ▸ hB)⟩
    subst D
    exact empty_simplex_chvatal_ok.2 n Finset.univ F hn hsub hF
  have hrank : ∀ A ∈ D, A.card ≤ 2 := by
    intro A hA
    by_contra! h
    exact hlarge ⟨A, hA, h⟩
  by_cases hempty : F = ∅
  · subst F
    exact empty_simplex_chvatal_ok.1 n D hn
  by_cases hcommon : ∃ i : Fin n, ∀ A ∈ F, i ∈ A
  · obtain ⟨i, hi⟩ := hcommon
    exact ⟨i, Finset.card_le_card fun A hA => Finset.mem_filter.mpr ⟨hsub hA, hi A hA⟩⟩
  have hsize : ∀ A ∈ F, A.card = 2 := by
    intro A hA
    have hle := hrank A (hsub hA)
    by_contra h2
    obtain ⟨i, hi⟩ := hF A hA A hA
    have hiA := (Finset.mem_inter.mp hi).1
    have hsingle : A.card ≤ 1 := by omega
    apply hcommon
    refine ⟨i, fun B hB => ?_⟩
    obtain ⟨j, hj⟩ := hF A hA B hB
    have hji := (Finset.card_le_one.mp hsingle) j (Finset.mem_inter.mp hj).1 i hiA
    exact hji ▸ (Finset.mem_inter.mp hj).2
  have hF3 : F.card ≤ 3 := by
    calc
      F.card ≤ ((Finset.univ : Finset (Fin n)).powersetCard 2).card :=
        Finset.card_le_card fun A hA => Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hsize A hA⟩
      _ = n.choose 2 := by simp
      _ ≤ 3 := Nat.choose_le_choose 2 hn3
  obtain ⟨A, hA⟩ := Finset.nonempty_iff_ne_empty.mpr hempty
  obtain ⟨u, v, huv, hAeq⟩ := Finset.card_eq_two.mp (hsize A hA)
  push Not at hcommon
  obtain ⟨B, hB, hvB⟩ := hcommon v
  have hvA : v ∈ A := by simp [hAeq]
  have huA : u ∈ A := by simp [hAeq]
  have huB : u ∈ B := by
    obtain ⟨w, hw⟩ := hF A hA B hB
    have hwA := (Finset.mem_inter.mp hw).1
    have hwB := (Finset.mem_inter.mp hw).2
    rw [hAeq, Finset.mem_insert, Finset.mem_singleton] at hwA
    rcases hwA with rfl | rfl
    · exact hwB
    · exact (hvB hwB).elim
  have hab : A ≠ B := fun eq => hvB (eq ▸ hvA)
  have hsD : {u} ∈ D := hD A (hsub hA) {u} (Finset.singleton_subset_iff.mpr huA)
  have hstars : 3 ≤ (D.filter fun X => u ∈ X).card := by
    have hnot : ({u} : Finset (Fin n)) ∉ ({A,B} : Finset (Finset (Fin n))) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨fun eq => by have hc := hsize A hA; rw [← eq, Finset.card_singleton] at hc; omega,
        fun eq => by have hc := hsize B hB; rw [← eq, Finset.card_singleton] at hc; omega⟩
    have h3 : ({({u} : Finset (Fin n)), A, B} : Finset (Finset (Fin n))).card = 3 := by
      rw [Finset.card_insert_of_notMem hnot, Finset.card_pair hab]
    rw [← h3]
    apply Finset.card_le_card
    intro X hX
    simp only [Finset.mem_insert, Finset.mem_singleton] at hX
    rcases hX with rfl | rfl | rfl
    · exact Finset.mem_filter.mpr ⟨hsD, Finset.mem_singleton_self _⟩
    · exact Finset.mem_filter.mpr ⟨hsub hA, huA⟩
    · exact Finset.mem_filter.mpr ⟨hsub hB, huB⟩
  exact ⟨u, hF3.trans hstars⟩

#print axioms small_dim3_chvatal_ok

end ChvatalDownsetDag.SmallDimUpToThreeChvatalWitness
