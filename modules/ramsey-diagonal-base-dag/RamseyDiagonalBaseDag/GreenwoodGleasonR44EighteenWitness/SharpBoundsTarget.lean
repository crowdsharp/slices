import RamseyDiagonalBaseDag.Specs
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

open scoped Classical

namespace RamseyDiagonalBaseDag.GreenwoodGleasonR44EighteenWitness

open RamseyDiagonalBaseDag.Specs

private def mono {N : ℕ} (red : Fin N → Fin N → Bool) (color : Bool)
    (s : Finset (Fin N)) : Prop :=
  ∀ u ∈ s, ∀ v ∈ s, u ≠ v → red u v = color

private def hasMono {N : ℕ} (red : Fin N → Fin N → Bool) (color : Bool)
    (n : ℕ) (s : Finset (Fin N)) : Prop :=
  ∃ t ⊆ s, t.card = n ∧ mono red color t

private theorem extendMono {N : ℕ} (red : Fin N → Fin N → Bool)
    (sym : ∀ u v, red u v = red v u) (color : Bool) (p : Fin N)
    {s t : Finset (Fin N)} {k : ℕ} (hp : p ∈ s)
    (ht : t ⊆ s) (hpt : p ∉ t) (hcard : t.card = k)
    (hclique : mono red color t) (hstar : ∀ u ∈ t, red p u = color) :
    hasMono red color (k + 1) s := by
  refine ⟨insert p t, Finset.insert_subset hp ht, ?_, ?_⟩
  · rw [Finset.card_insert_of_notMem hpt, hcard]
  · intro u hu v hv hne
    rcases Finset.mem_insert.mp hu with hu' | hu'
    · subst u
      exact hstar v ((Finset.mem_insert.mp hv).resolve_left (Ne.symm hne))
    · rcases Finset.mem_insert.mp hv with hv' | hv'
      · subst v
        rw [sym]
        exact hstar u hu'
      · exact hclique u hu' v hv' hne

private theorem singletonMono {N : ℕ} (red : Fin N → Fin N → Bool)
    (color : Bool) (s : Finset (Fin N)) (h : 1 ≤ s.card) : hasMono red color 1 s := by
  obtain ⟨x, hx⟩ := Finset.card_pos.mp h
  refine ⟨{x}, Finset.singleton_subset_iff.mpr hx, by simp, ?_⟩
  intro u hu v hv hne
  simp only [Finset.mem_singleton] at hu hv
  exact (hne (hu.trans hv.symm)).elim

private theorem ramseyOn {N : ℕ} (red : Fin N → Fin N → Bool)
    (sym : ∀ u v, red u v = red v u) :
    ∀ (a b : ℕ) (s : Finset (Fin N)), Nat.choose (a + b) a ≤ s.card →
      hasMono red true (a + 1) s ∨ hasMono red false (b + 1) s := by
  intro a
  induction a with
  | zero =>
    intro b s hs
    exact Or.inl (singletonMono red true s (by simpa using hs))
  | succ a ih =>
    intro b
    induction b with
    | zero =>
      intro s hs
      exact Or.inr (singletonMono red false s (by simpa using hs))
    | succ b jh =>
      intro s hs
      have hpos : 0 < s.card :=
        (Nat.choose_pos (show a + 1 ≤ a + 1 + (b + 1) by omega)).trans_le hs
      obtain ⟨p, hp⟩ := Finset.card_pos.mp hpos
      let others := s.erase p
      let pos := others.filter fun u => red p u = true
      let neg := others.filter fun u => ¬ red p u = true
      have hcount : pos.card + neg.card = others.card :=
        Finset.card_filter_add_card_filter_not (fun u => red p u = true)
      have hsize : others.card = s.card - 1 := Finset.card_erase_of_mem hp
      have hpascal : Nat.choose (a + 1 + (b + 1)) (a + 1) =
          Nat.choose (a + (b + 1)) a + Nat.choose (a + 1 + b) (a + 1) := by
        have hn : a + 1 + (b + 1) = (a + (b + 1)) + 1 := by omega
        have hn' : a + 1 + b = a + (b + 1) := by omega
        rw [hn, hn', Nat.choose_succ_succ]
      rw [hpascal] at hs
      by_cases hposCard : Nat.choose (a + (b + 1)) a ≤ pos.card
      · have posSub : pos ⊆ s := (Finset.filter_subset _ _).trans (Finset.erase_subset _ _)
        rcases ih (b + 1) pos hposCard with ⟨t, ht, hc, hm⟩ | ⟨t, ht, hc, hm⟩
        · refine Or.inl (extendMono red sym true p hp (ht.trans posSub) ?_ hc hm ?_)
          · intro hpt
            exact (Finset.mem_erase.mp (Finset.mem_filter.mp (ht hpt)).1).1 rfl
          · intro u hu
            exact (Finset.mem_filter.mp (ht hu)).2
        · exact Or.inr ⟨t, ht.trans posSub, hc, hm⟩
      · have hnegCard : Nat.choose (a + 1 + b) (a + 1) ≤ neg.card := by omega
        have negSub : neg ⊆ s := (Finset.filter_subset _ _).trans (Finset.erase_subset _ _)
        rcases jh neg hnegCard with ⟨t, ht, hc, hm⟩ | ⟨t, ht, hc, hm⟩
        · exact Or.inl ⟨t, ht.trans negSub, hc, hm⟩
        · refine Or.inr (extendMono red sym false p hp (ht.trans negSub) ?_ hc hm ?_)
          · intro hpt
            exact (Finset.mem_erase.mp (Finset.mem_filter.mp (ht hpt)).1).1 rfl
          · intro u hu
            exact Bool.eq_false_iff.mpr (Finset.mem_filter.mp (ht hu)).2
private def neighbors {N : ℕ} (red : Fin N → Fin N → Bool) (s : Finset (Fin N)) (p : Fin N) :
    Finset (Fin N) := s.filter fun v => red p v = true

private def nonneighbors {N : ℕ} (red : Fin N → Fin N → Bool) (s : Finset (Fin N)) (p : Fin N) :
    Finset (Fin N) := (s.erase p).filter fun v => ¬ red p v = true

private theorem neighbor_ne {N : ℕ} {red : Fin N → Fin N → Bool} {s : Finset (Fin N)}
    {p v : Fin N} (diag : ∀ u, red u u = false) (h : v ∈ neighbors red s p) : v ≠ p := by
  intro he
  subst v
  have hp := (Finset.mem_filter.mp h).2
  rw [diag] at hp
  contradiction

private theorem degree_cut {N : ℕ} (red : Fin N → Fin N → Bool) (s : Finset (Fin N))
    (diag : ∀ u, red u u = false) (p : Fin N) (hp : p ∈ s) :
    (neighbors red s p).card + (nonneighbors red s p).card + 1 = s.card := by
  have he : (s.erase p).filter (fun v => red p v = true) = neighbors red s p := by
    ext v
    constructor
    · intro hv
      obtain ⟨hv, hc⟩ := Finset.mem_filter.mp hv
      exact Finset.mem_filter.mpr ⟨(Finset.mem_erase.mp hv).2, hc⟩
    · intro hv
      obtain ⟨hvs, hc⟩ := Finset.mem_filter.mp hv
      exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨neighbor_ne diag hv, hvs⟩, hc⟩
  have h := Finset.card_filter_add_card_filter_not (s := s.erase p)
    (fun v => red p v = true)
  change ((s.erase p).filter (fun v => red p v = true)).card +
    (nonneighbors red s p).card = (s.erase p).card at h
  rw [he, Finset.card_erase_of_mem hp] at h
  have hs := Finset.card_pos.mpr (show s.Nonempty from ⟨p, hp⟩)
  omega

private theorem even_degrees {N : ℕ} (red : Fin N → Fin N → Bool)
    (diag : ∀ u, red u u = false) (sym : ∀ u v, red u v = red v u)
    (s : Finset (Fin N)) : Even (∑ u ∈ s, (neighbors red s u).card) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert p s hp ih =>
    have hpDeg : neighbors red (insert p s) p = neighbors red s p := by
      simp [neighbors, Finset.filter_insert, diag]
    have bump (u : Fin N) :
        (neighbors red (insert p s) u).card =
          (neighbors red s u).card + if red p u = true then 1 else 0 := by
      have hnp : p ∉ neighbors red s u := fun h => hp (Finset.mem_filter.mp h).1
      simp only [neighbors, Finset.filter_insert]
      rw [sym u p]
      split_ifs with h
      · exact Finset.card_insert_of_notMem hnp
      · simp
    rw [Finset.sum_insert hp, hpDeg]
    simp_rw [bump, Finset.sum_add_distrib, Finset.sum_boole]
    change Even ((neighbors red s p).card +
      ((∑ u ∈ s, (neighbors red s u).card) + (neighbors red s p).card))
    obtain ⟨k, hk⟩ := ih
    refine ⟨k + (neighbors red s p).card, ?_⟩
    omega

private theorem pairMono {N : ℕ} (red : Fin N → Fin N → Bool)
    (sym : ∀ u v, red u v = red v u) (u v : Fin N) (h : red u v = true) :
    mono red true ({u, v} : Finset (Fin N)) := by
  intro a ha b hb hab
  simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
  all_goals first | contradiction | exact h | exact (sym _ _).trans h

private theorem r34 {N : ℕ} (red : Fin N → Fin N → Bool)
    (diag : ∀ u, red u u = false) (sym : ∀ u v, red u v = red v u)
    (S : Finset (Fin N)) (hS : 9 ≤ S.card) : hasMono red true 3 S ∨ hasMono red false 4 S := by
  obtain ⟨s, hsS, hs⟩ := Finset.exists_subset_card_eq hS
  suffices h : hasMono red true 3 s ∨ hasMono red false 4 s by
    rcases h with ⟨t, ht, hc, hm⟩ | ⟨t, ht, hc, hm⟩
    · exact Or.inl ⟨t, ht.trans hsS, hc, hm⟩
    · exact Or.inr ⟨t, ht.trans hsS, hc, hm⟩
  by_contra! h
  obtain ⟨noRed, noBlue⟩ := h
  have allThree (p : Fin N) (hp : p ∈ s) : (neighbors red s p).card = 3 := by
    have maxThree : (neighbors red s p).card ≤ 3 := by
      by_contra! h4
      obtain ⟨t, hts, ht⟩ := Finset.exists_subset_card_eq (show 4 ≤ (neighbors red s p).card by omega)
      apply noBlue
      refine ⟨t, hts.trans (Finset.filter_subset _ _), ht, ?_⟩
      intro u hu v hv huv
      apply Bool.eq_false_iff.mpr
      intro huvRed
      apply noRed
      have hpair : ({u, v} : Finset (Fin N)) ⊆ t :=
        Finset.insert_subset hu (Finset.singleton_subset_iff.mpr hv)
      have hpn : p ∉ ({u, v} : Finset (Fin N)) :=
        fun hmem => neighbor_ne diag (hts (hpair hmem)) rfl
      refine extendMono red sym true p hp (hpair.trans (hts.trans (Finset.filter_subset _ _)))
        hpn (Finset.card_eq_two.mpr ⟨u, v, huv, rfl⟩) (pairMono red sym u v huvRed) ?_
      intro w hw
      exact (Finset.mem_filter.mp (hts (hpair hw))).2
    have minThree : 3 ≤ (neighbors red s p).card := by
      by_contra! hLow
      have hcut := degree_cut red s diag p hp
      have h6 : 6 ≤ (nonneighbors red s p).card := by omega
      have hSub : nonneighbors red s p ⊆ s := (Finset.filter_subset _ _).trans (Finset.erase_subset _ _)
      have hbin : Nat.choose (2+2) 2 ≤ (nonneighbors red s p).card := h6
      rcases ramseyOn red sym 2 2 (nonneighbors red s p) hbin with ⟨t, ht, hc, hm⟩ | ⟨t, ht, hc, hm⟩
      · exact noRed ⟨t, ht.trans hSub, hc, hm⟩
      · apply noBlue
        refine extendMono red sym false p hp (ht.trans hSub) ?_ hc hm ?_
        · intro hpt
          exact (Finset.mem_erase.mp (Finset.mem_filter.mp (ht hpt)).1).1 rfl
        · intro w hw
          exact Bool.eq_false_iff.mpr (Finset.mem_filter.mp (ht hw)).2
    omega
  have hsum : (∑ p ∈ s, (neighbors red s p).card) = 27 := by
    rw [Finset.sum_const_nat (m := 3) allThree, hs]
  have hev := even_degrees red diag sym s
  rw [hsum] at hev
  obtain ⟨w, hw⟩ := hev
  omega

theorem greenwood_gleason_r44_ok : RamseyDiagonalBaseDag.Specs.GreenwoodGleasonR44EighteenWitnessSpec := by
  intro N red hN diag sym
  let v : Fin N := ⟨0, by omega⟩
  let s : Finset (Fin N) := Finset.univ
  have hs : (s : Finset (Fin N)).card = N := by simp [s]
  have hv : v ∈ s := Finset.mem_univ _
  have hcount := degree_cut red s diag v hv
  by_cases hy : 9 ≤ (neighbors red s v).card
  · rcases r34 red diag sym (neighbors red s v) hy with ⟨t, ht, hc, hm⟩ | ⟨t, ht, hc, hm⟩
    · obtain ⟨u, _, hu, hmono⟩ := extendMono red sym true v hv
        (ht.trans (Finset.filter_subset _ _))
        (fun hvt => neighbor_ne diag (ht hvt) rfl) hc hm
        (fun w hw => (Finset.mem_filter.mp (ht hw)).2)
      exact Or.inl ⟨u, hu, hmono⟩
    · exact Or.inr ⟨t, hc, hm⟩
  · have hn : 9 ≤ (nonneighbors red s v).card := by omega
    let flip (a b : Fin N) := if a = b then false else !red a b
    have diagFlip (a : Fin N) : flip a a = false := by simp [flip]
    have symFlip (a b : Fin N) : flip a b = flip b a := by simp [flip, eq_comm, sym a b]
    have convertColor {t : Finset (Fin N)} {color : Bool}
        (hm : mono flip color t) : mono red (!color) t := by
      intro u hu w hw hne
      have h := hm u hu w hw hne
      simp only [flip, if_neg hne] at h
      cases color <;> cases he : red u w <;> simp_all
    rcases r34 flip diagFlip symFlip (nonneighbors red s v) hn with ⟨t, ht, hc, hm⟩ | ⟨t, ht, hc, hm⟩
    · have hvt : v ∉ t := fun h => (Finset.mem_erase.mp (Finset.mem_filter.mp (ht h)).1).1 rfl
      obtain ⟨u, _, hu, hmono⟩ := extendMono red sym false v hv
        (ht.trans ((Finset.filter_subset _ _).trans (Finset.erase_subset _ _))) hvt hc
        (convertColor hm) (fun w hw => Bool.eq_false_iff.mpr (Finset.mem_filter.mp (ht hw)).2)
      exact Or.inr ⟨u, hu, hmono⟩
    · exact Or.inl ⟨t, hc, convertColor hm⟩

end RamseyDiagonalBaseDag.GreenwoodGleasonR44EighteenWitness
