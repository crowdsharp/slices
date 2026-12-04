import TwinJacobsthal.MillsSixWheel
import TwinJacobsthal.BuchstabCollisionTransfer

namespace TwinJacobsthal
noncomputable section

def millsSixPrimes (z : ℝ) : Finset ℕ := (roughSievePrimes z).filter (fun p => 5 ≤ p)

theorem mem_millsSixPrimes {z : ℝ} (hz : 0 ≤ z) (p : ℕ) :
    p ∈ millsSixPrimes z ↔ p.Prime ∧ 5 ≤ p ∧ (p : ℝ) ≤ z := by
  simp only [millsSixPrimes, Finset.mem_filter, mem_roughSievePrimes hz]
  tauto

theorem millsSix_coprime_prime {p : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) : Nat.Coprime 6 p := by
  change Nat.Coprime (2 * 3) p
  exact Nat.coprime_mul_iff_left.mpr
    ⟨(Nat.coprime_primes Nat.prime_two hp).mpr (by omega),
     (Nat.coprime_primes Nat.prime_three hp).mpr (by omega)⟩

def millsSixBadResidues (a h p : ℕ) : Finset ℕ :=
  affineResiduePreimage 6 (a + millsSixOffset a h) p {0} ∪
    affineResiduePreimage 6 (a + millsSixOffset a h + 2 * h) p {0}

theorem millsSixBadResidues_bounded {a h p t : ℕ}
    (ht : t ∈ millsSixBadResidues a h p) : t < p := by
  rcases Finset.mem_union.mp ht with ht | ht <;> exact affineResiduePreimage_bounded ht

theorem millsSixBadResidues_card_le_two (a h : ℕ) {p : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) :
    (millsSixBadResidues a h p).card ≤ 2 := by
  have hc := millsSix_coprime_prime hp h5
  have hs (b : ℕ) : (affineResiduePreimage 6 b p {0}).card = 1 := by
    rw [affineResiduePreimage_card 6 b p hp.pos hc {0} (by simpa using hp.pos)]
    simp
  exact (Finset.card_union_le _ _).trans (by rw [hs, hs])

theorem mod_mem_millsSixBadResidues (a h p t : ℕ) (hp : 0 < p) :
    t % p ∈ millsSixBadResidues a h p ↔
      p ∣ millsSixPoint a h t ∨ p ∣ millsSixPoint a h t + 2 * h := by
  simp only [millsSixBadResidues, Finset.mem_union, mod_mem_affineResiduePreimage hp,
    Finset.mem_singleton, ← Nat.dvd_iff_mod_eq_zero, millsSixPoint]
  simp only [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]

/-- The wheel removes exactly the small-prime obstruction needed here; the
remaining residue tests supply roughness for both shifted integers. -/
theorem millsSixPoint_rough_iff {z : ℝ} (hz : 0 ≤ z) (a h t : ℕ) :
    (RoughAtReal z (millsSixPoint a h t) ∧ RoughAtReal z (millsSixPoint a h t + 2 * h)) ↔
      ∀ p ∈ millsSixPrimes z, t % p ∉ millsSixBadResidues a h p := by
  constructor
  · rintro ⟨ha, hb⟩ p hp hh
    have hd := (mem_millsSixPrimes hz p).mp hp
    rcases (mod_mem_millsSixBadResidues a h p t hd.1.pos).mp hh with hh | hh
    · exact (not_lt_of_ge hd.2.2) (ha p hd.1 hh)
    · exact (not_lt_of_ge hd.2.2) (hb p hd.1 hh)
  · intro hs
    have hsmall := millsSixPoint_small_primes a h t
    have hcases (p : ℕ) (hp : p.Prime) : p = 2 ∨ p = 3 ∨ 5 ≤ p := by
      have hp2 := hp.two_le
      have hp4 : p ≠ 4 := by intro he; subst p; exact (by decide : ¬ Nat.Prime 4) hp
      omega
    constructor <;> intro p hp hd
    · rcases hcases p hp with rfl | rfl | h5
      · exact (hsmall.1 hd).elim
      · exact (hsmall.2.1 hd).elim
      · apply lt_of_not_ge
        intro hle
        exact hs p ((mem_millsSixPrimes hz p).mpr ⟨hp, h5, hle⟩)
          ((mod_mem_millsSixBadResidues a h p t hp.pos).mpr (Or.inl hd))
    · rcases hcases p hp with rfl | rfl | h5
      · exact (hsmall.2.2.1 hd).elim
      · exact (hsmall.2.2.2 hd).elim
      · apply lt_of_not_ge
        intro hle
        exact hs p ((mem_millsSixPrimes hz p).mpr ⟨hp, h5, hle⟩)
          ((mod_mem_millsSixBadResidues a h p t hp.pos).mpr (Or.inr hd))

def millsSixSurvivors (β : ℝ) (r h : ℕ) (x : ℝ) : Finset ℕ :=
  (Finset.range (millsSixLength β h x)).filter (fun t =>
    ∀ p ∈ millsSixPrimes (millsPaperRoughCutoff β r x),
      t % p ∉ millsSixBadResidues (millsIntervalFirst β x) h p)

theorem millsSixSurvivors_image_subset {β x : ℝ} (hβ : 1 ≤ β) (hx : 0 ≤ x) (r h : ℕ) :
    (millsSixSurvivors β r h x).image (millsSixPoint (millsIntervalFirst β x) h) ⊆
      millsRoughPairs β r h x := by
  intro n hn
  obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hn
  have hd := Finset.mem_filter.mp ht
  have hz : 0 ≤ millsPaperRoughCutoff β r x :=
    (Real.rpow_nonneg hx _).trans (millsPaperRoughCutoff_ge_power hβ hx r)
  exact mem_millsRoughPairs.mpr
    ⟨millsSixPoint_in_power_interval hx h t (Finset.mem_range.mp hd.1),
      (millsSixPoint_rough_iff hz _ h t).mpr hd.2⟩

theorem millsSixSurvivors_card_le {β x : ℝ} (hβ : 1 ≤ β) (hx : 0 ≤ x) (r h : ℕ) :
    (millsSixSurvivors β r h x).card ≤ (millsRoughPairs β r h x).card := by
  have hi := Finset.card_image_of_injective (millsSixSurvivors β r h x)
    (millsSixPoint_injective (millsIntervalFirst β x) h)
  rw [← hi]
  exact Finset.card_le_card (millsSixSurvivors_image_subset hβ hx r h)

/-- Direct count from a genuine certified candidate on primes at least 5.
The same candidate supplies the main term and refined root budget. -/
theorem millsRoughPairs_lower_of_six_candidate {β x : ℝ} (hβ : 1 ≤ β) (hx : 0 ≤ x)
    (r h : ℕ) (c : BuchstabCandidate false (millsSixPrimes (millsPaperRoughCutoff β r x))) :
    (millsSixLength β h x : ℚ) * c.main - c.rootError ≤
      ((millsRoughPairs β r h x).card : ℚ) := by
  have hz : 0 ≤ millsPaperRoughCutoff β r x :=
    (Real.rpow_nonneg hx _).trans (millsPaperRoughCutoff_ge_power hβ hx r)
  have hprime p hp := ((mem_millsSixPrimes hz p).mp hp).1
  have h5 p hp := ((mem_millsSixPrimes hz p).mp hp).2.1
  have hf := c.interval_lower_at_most_two hprime (fun p hp => by have := h5 p hp; omega)
    (millsSixBadResidues (millsIntervalFirst β x) h)
    (fun _ _ _ ht => millsSixBadResidues_bounded ht)
    (fun p hp => millsSixBadResidues_card_le_two _ h (hprime p hp) (h5 p hp))
    (millsSixLength β h x)
  have hm : ((millsSixSurvivors β r h x).card : ℚ) ≤ (millsRoughPairs β r h x).card := by
    exact_mod_cast millsSixSurvivors_card_le hβ hx r h
  exact hf.trans hm

end
end TwinJacobsthal
