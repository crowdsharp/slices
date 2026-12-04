import TwinJacobsthal.ResidueCovering
import Mathlib.Data.Finset.Card

/-! Bridge from labelled pairs to the manuscript's finite sets of residue classes.
Members are canonical integer representatives 0≤r<p. Empty sets are allowed. -/
namespace TwinJacobsthal

/-- Any set of cardinality at most two is contained in a labelled pair. -/
theorem subset_pair_of_card_le_two (s : Finset ℤ) (hs : s.card ≤ 2) :
    ∃ a b : ℤ, ∀ x ∈ s, x = a ∨ x = b := by
  classical
  by_cases he : s.Nonempty
  · obtain ⟨a, ha⟩ := he
    have hc : (s.erase a).card ≤ 1 := by
      rw [Finset.card_erase_of_mem ha]
      omega
    obtain ⟨b, hb⟩ := Finset.card_le_one_iff_subset_singleton.mp hc
    refine ⟨a, b, ?_⟩
    intro x hx
    by_cases hxa : x = a
    · exact Or.inl hxa
    · exact Or.inr (Finset.mem_singleton.mp (hb (Finset.mem_erase.mpr ⟨hxa, hx⟩)))
  · exact ⟨0, 0, fun _ hx => (he ⟨_, hx⟩).elim⟩

/-- The cardinality formulation of an admissible covering from Proposition 2.1. -/
def SetCoverable (ps : List ℕ) (M : ℕ) : Prop :=
  ∃ F : ℕ → Finset ℤ,
    (∀ p ∈ ps, (F p).card ≤ if p = 2 then 1 else 2) ∧
    (∀ p ∈ ps, ∀ r ∈ F p, 0 ≤ r ∧ r < p) ∧
    ∀ q : ℕ, 1 ≤ q → q ≤ M → ∃ p ∈ ps, (q : ℤ) % p ∈ F p

/-- Empty classes can be padded, while identical labels represent one class. -/
theorem setCoverable_iff_coverable {ps : List ℕ} (hp : PrimeSupport ps) (M : ℕ) :
    SetCoverable ps M ↔ Coverable ps M := by
  classical
  constructor
  · rintro ⟨F, hcard, hrange, hc⟩
    have hlabels : ∀ p : ℕ, ∃ a b : ℤ,
        (p ∈ ps → ∀ r ∈ F p, r = a ∨ r = b) ∧ (p = 2 → a = b) := by
      intro p
      by_cases hmem : p ∈ ps
      · by_cases hp2 : p = 2
        · have hs : (F p).card ≤ 1 := by simpa [hp2] using hcard p hmem
          obtain ⟨a, ha⟩ := Finset.card_le_one_iff_subset_singleton.mp hs
          exact ⟨a, a, fun _ r hr => Or.inl (Finset.mem_singleton.mp (ha hr)), fun _ => rfl⟩
        · obtain ⟨a, b, hab⟩ := subset_pair_of_card_le_two (F p) (by
            simpa [hp2] using hcard p hmem)
          exact ⟨a, b, fun _ => hab, fun he => (hp2 he).elim⟩
      · exact ⟨0, 0, fun hh => (hmem hh).elim, fun _ => rfl⟩
    choose u v huv using hlabels
    refine ⟨u, v, ?_, ?_⟩
    · intro _; rw [(huv 2).2 rfl]
    · intro q hq hqM
      obtain ⟨p, hmem, hhit⟩ := hc q hq hqM
      have hcanonical := hrange p hmem ((q : ℤ) % p) hhit
      obtain hu | hv := (huv p).1 hmem ((q : ℤ) % p) hhit
      · exact ⟨p, hmem, Or.inl (by rw [← hu, Int.emod_emod])⟩
      · exact ⟨p, hmem, Or.inr (by rw [← hv, Int.emod_emod])⟩
  · rintro ⟨u, v, he, hc⟩
    refine ⟨fun p => {u p % p, v p % p}, ?_, ?_, ?_⟩
    · intro p hmem
      by_cases hp2 : p = 2
      · subst p
        simp [he hmem]
      · simpa [hp2] using (Finset.card_le_two (a := u p % p) (b := v p % p))
    · intro p hmem r hr
      have hp0 : (0 : ℤ) < p := by exact_mod_cast (hp.2 p hmem).pos
      rcases Finset.mem_insert.mp hr with rfl | hr
      · exact ⟨Int.emod_nonneg _ (ne_of_gt hp0), Int.emod_lt_of_pos _ hp0⟩
      · have heq := Finset.mem_singleton.mp hr
        subst r
        exact ⟨Int.emod_nonneg _ (ne_of_gt hp0), Int.emod_lt_of_pos _ hp0⟩
    · intro q hq hqM
      obtain ⟨p, hmem, hu | hv⟩ := hc q hq hqM
      · exact ⟨p, hmem, by simp [hu]⟩
      · exact ⟨p, hmem, by simp [hv]⟩

/-- Proposition 2.1(1), explicitly in the manuscript's finite-set formulation. -/
theorem setCoverable_iff_pairedObstruction {ps : List ℕ} (hp : PrimeSupport ps) (M : ℕ) :
    SetCoverable ps M ↔ PairedObstruction ps.prod M :=
  (setCoverable_iff_coverable hp M).trans (coverable_iff_pairedObstruction hp M)

end TwinJacobsthal
