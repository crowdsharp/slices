import ErdosKoRadoDag.Specs

open scoped Classical

namespace ErdosKoRadoDag.KatonaCyclicWindowAtMostKWitness


theorem katona_cyclic_window_ok : ErdosKoRadoDag.Specs.KatonaCyclicWindowAtMostKWitnessSpec := by
  classical
  intro n k F π hk hn _ hinter
  let offset (a b : Fin n) := (a.val + n - b.val) % n
  let window (s : Fin n) := Finset.univ.filter (fun x : Fin n => offset (π x) s < k)
  let hits := Finset.univ.filter (fun s : Fin n => window s ∈ F)
  change hits.card ≤ k
  have offsetValue (a b : Fin n) :
      offset a b = if b.val ≤ a.val then a.val - b.val else a.val + n - b.val := by
    have ha := a.isLt
    have hb := b.isLt
    by_cases h : b.val ≤ a.val
    · simp only [offset, ite_eq_left h]
      have he : a.val + n - b.val = (a.val - b.val) + n := by omega
      rw [he, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    · simp only [offset, ite_eq_right h]
      exact Nat.mod_eq_of_lt (by omega)
  have overlapOffsets (s t z : Fin n) (hs : offset z s < k) (ht : offset z t < k) :
      offset t s < k ∨ n - k < offset t s := by
    have hsN := s.isLt
    have htN := t.isLt
    have hzN := z.isLt
    simp only [offsetValue] at hs ht ⊢
    split_ifs at hs ht ⊢ <;> omega
  have close (s t : Fin n) (hs : s ∈ hits) (ht : t ∈ hits) :
      offset t s < k ∨ n - k < offset t s := by
    obtain ⟨x, hx⟩ := hinter (window s) (Finset.mem_filter.mp hs).2
      (window t) (Finset.mem_filter.mp ht).2
    obtain ⟨hxS, hxT⟩ := Finset.mem_inter.mp hx
    exact overlapOffsets s t (π x) (Finset.mem_filter.mp hxS).2 (Finset.mem_filter.mp hxT).2
  have sameOffset (s t base : Fin n) (h : offset s base = offset t base) : s = t := by
    apply Fin.ext
    have hs := s.isLt
    have ht := t.isLt
    have hb := base.isLt
    simp only [offsetValue] at h
    split_ifs at h <;> omega
  have opposite (s t base : Fin n) (h : offset t base = offset s base + (n - k)) :
      offset t s = n - k := by
    have hs := s.isLt
    have ht := t.isLt
    have hb := base.isLt
    simp only [offsetValue] at h ⊢
    split_ifs at h ⊢ <;> omega
  by_cases hHits : hits.Nonempty
  · obtain ⟨base, hbase⟩ := hHits
    let slot (s : Fin n) : ℕ :=
      if offset s base < k then offset s base else offset s base - (n - k)
    calc
      hits.card ≤ (Finset.range k).card := by
        apply Finset.card_le_card_of_injOn slot
        · intro s hs
          apply Finset.mem_range.mpr
          have hh := close base s hbase hs
          have hn' : offset s base < n := Nat.mod_lt _ (by omega)
          dsimp only [slot]
          split_ifs <;> omega
        · intro s hs t ht h
          have hsb := close base s hbase hs
          have htb := close base t hbase ht
          by_cases hslo : offset s base < k <;> by_cases htlo : offset t base < k
          · exact sameOffset s t base (by simpa [slot, hslo, htlo] using h)
          · exfalso
            have he : offset s base = offset t base - (n - k) := by simpa [slot, hslo, htlo] using h
            have hd := opposite s t base (by omega)
            have hc := close s t hs ht
            omega
          · exfalso
            have he : offset s base - (n - k) = offset t base := by simpa [slot, hslo, htlo] using h
            have hd := opposite t s base (by omega)
            have hc := close t s ht hs
            omega
          · apply sameOffset s t base
            have he : offset s base - (n - k) = offset t base - (n - k) := by
              simpa [slot, hslo, htlo] using h
            omega
      _ = k := Finset.card_range k
  · rw [Finset.not_nonempty_iff_eq_empty.mp hHits, Finset.card_empty]
    exact Nat.zero_le k

end ErdosKoRadoDag.KatonaCyclicWindowAtMostKWitness
