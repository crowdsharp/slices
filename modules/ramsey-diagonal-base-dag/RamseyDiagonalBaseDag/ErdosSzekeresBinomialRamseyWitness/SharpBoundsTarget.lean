import RamseyDiagonalBaseDag.Specs

open scoped Classical

namespace RamseyDiagonalBaseDag.ErdosSzekeresBinomialRamseyWitness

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
theorem erdos_szekeres_binomial_ramsey_ok : RamseyDiagonalBaseDag.Specs.ErdosSzekeresBinomialRamseyWitnessSpec := by
  intro k N red hk hN _ hsym
  have hk' : k - 1 + 1 = k := by omega
  have hs : Nat.choose ((k - 1) + (k - 1)) (k - 1) ≤ (Finset.univ : Finset (Fin N)).card := by
    have htop : (k - 1) + (k - 1) = 2 * k - 2 := by omega
    simpa [htop] using hN
  have h := ramseyOn red hsym (k - 1) (k - 1) Finset.univ hs
  rw [hk'] at h
  rcases h with ⟨t, _, hc, hm⟩ | ⟨t, _, hc, hm⟩
  · exact Or.inl ⟨t, hc, hm⟩
  · exact Or.inr ⟨t, hc, hm⟩

end RamseyDiagonalBaseDag.ErdosSzekeresBinomialRamseyWitness
