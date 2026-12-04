import TwinJacobsthal.PrimePoolSearch
import TwinJacobsthal.TwinChords

namespace TwinJacobsthal

/-- Any list of at most two positions per distinct odd modulus can be covered.
There is no requirement that the moduli exceed the interval length. -/
theorem natCoversOn_of_length_le {ps xs : List ℕ} (hn : ps.Nodup)
    (hp : ∀ p ∈ ps, 0 < p) (h2 : 2 ∉ ps) (hlen : xs.length ≤ 2*ps.length) :
    NatCoversOn ps xs := by
  induction ps generalizing xs with
  | nil =>
    have : xs = [] := List.length_eq_zero_iff.mp (by simpa using hlen)
    subst xs
    exact ⟨fun _ => 0,fun _ => 0,by simp,by simp⟩
  | cons p ps ih =>
    have hnod := List.nodup_cons.mp hn
    have hpos := hp p (by simp)
    have hne : p ≠ 2 := by intro he; subst p; exact h2 (by simp)
    have ih' (ys : List ℕ) (hy : ys.length ≤ 2*ps.length) : NatCoversOn ps ys :=
      ih hnod.2 (fun q hq => hp q (by simp [hq])) (fun hh => h2 (by simp [hh])) hy
    cases xs with
    | nil => exact ⟨fun _ => 0,fun _ => 0,by simp,by simp⟩
    | cons x xs =>
      cases xs with
      | nil =>
        apply (natCoversOn_cons hpos hnod.1).mpr
        refine ⟨x%p,Nat.mod_lt _ hpos,x%p,Nat.mod_lt _ hpos,fun he => (hne he).elim,?_⟩
        have hc : NatCoversOn ps [] := ⟨fun _ => 0,fun _ => 0,by simp,by simp⟩
        simpa [uncovered] using hc
      | cons y ys =>
        have hc : NatCoversOn ps ys := ih' ys (by simp only [List.length_cons] at hlen; omega)
        apply (natCoversOn_cons hpos hnod.1).mpr
        refine ⟨x%p,Nat.mod_lt _ hpos,y%p,Nat.mod_lt _ hpos,fun he => (hne he).elim,?_⟩
        apply hc.mono
        intro z hz
        obtain ⟨hm,hx,hy⟩ := (mem_uncovered _ _ _ _ _).mp hz
        simp only [List.mem_cons] at hm
        rcases hm with rfl | rfl | hm
        · exact (hx rfl).elim
        · exact (hy rfl).elim
        · exact hm

/-- A single freely chosen residue at each distinct modulus covers any list
whose length is at most the number of available moduli. -/
theorem singleResidues_of_length_le {ps xs : List ℕ} (hn : ps.Nodup)
    (hlen : xs.length ≤ ps.length) :
    ∃ c : ℕ → ℤ, ∀ x ∈ xs, ∃ p ∈ ps, (x : ℤ)%p = c p%p := by
  induction ps generalizing xs with
  | nil =>
    have : xs = [] := List.length_eq_zero_iff.mp (by simpa using hlen)
    subst xs
    exact ⟨fun _ => 0,by simp⟩
  | cons p ps ih =>
    have hnod := List.nodup_cons.mp hn
    cases xs with
    | nil => exact ⟨fun _ => 0,by simp⟩
    | cons x xs =>
      obtain ⟨c,hc⟩ := ih hnod.2 (by simpa using hlen)
      refine ⟨fun q => if q=p then (x : ℤ) else c q,?_⟩
      intro y hy
      rcases List.mem_cons.mp hy with rfl | hy
      · exact ⟨p,by simp,by simp⟩
      · obtain ⟨q,hq,hcov⟩ := hc y hy
        have hqp : q ≠ p := by intro he; subst q; exact hnod.1 hq
        exact ⟨q,by simp [hq],by simpa [hqp] using hcov⟩

/-- Finite-set form of the two-residue completion rule. -/
theorem natCoversOn_of_card_le {ps : List ℕ} {T : Finset ℕ} (hn : ps.Nodup)
    (hp : ∀ p ∈ ps, 0 < p) (h2 : 2 ∉ ps) (hcard : T.card ≤ 2*ps.length) :
    NatCoversOn ps T.toList :=
  natCoversOn_of_length_le hn hp h2 (by simpa using hcard)

/-- Finite-set form of the one-residue completion rule, used for fixed chords. -/
theorem singleResidues_of_card_le {ps : List ℕ} {T : Finset ℕ} (hn : ps.Nodup)
    (hcard : T.card ≤ ps.length) :
    ∃ c : ℕ → ℤ, ∀ x ∈ T, ∃ p ∈ ps, (x : ℤ)%p = c p%p := by
  obtain ⟨c,hc⟩ := singleResidues_of_length_le hn (xs := T.toList) (by simpa using hcard)
  exact ⟨c, fun x hx => hc x (Finset.mem_toList.mpr hx)⟩

end TwinJacobsthal
