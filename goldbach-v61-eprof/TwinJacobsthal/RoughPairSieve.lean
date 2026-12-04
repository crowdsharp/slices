import TwinJacobsthal.MillsEndpointTransfer
import TwinJacobsthal.ShiftedPrimeSieve
import TwinJacobsthal.AffineResidueCounting

open scoped BigOperators
namespace TwinJacobsthal
noncomputable section

/-- All primes at or below a real roughness cutoff, including 2 and 3. -/
def roughSievePrimes (z : ℝ) : Finset ℕ := (Finset.range (⌊z⌋₊ + 1)).filter Nat.Prime

theorem mem_roughSievePrimes {z : ℝ} (hz : 0 ≤ z) (p : ℕ) :
    p ∈ roughSievePrimes z ↔ p.Prime ∧ (p : ℝ) ≤ z := by
  simp only [roughSievePrimes, Finset.mem_filter, Finset.mem_range, Nat.lt_succ_iff,
    Nat.le_floor_iff hz]
  exact and_comm

theorem roughAtReal_iff_sieve_primes {z : ℝ} (hz : 0 ≤ z) (n : ℕ) :
    RoughAtReal z n ↔ ∀ p ∈ roughSievePrimes z, ¬ p ∣ n := by
  constructor
  · intro hr p hp hd
    have hh := (mem_roughSievePrimes hz p).mp hp
    exact (not_lt_of_ge hh.2) (hr p hh.1 hd)
  · intro hs p hp hd
    by_contra hle
    exact hs p ((mem_roughSievePrimes hz p).mpr ⟨hp, le_of_not_gt hle⟩) hd

/-- The two translated zero classes. Their union automatically preserves
collisions, including parity and primes dividing the fixed shift. -/
def roughPairResidues (a h p : ℕ) : Finset ℕ :=
  affineResiduePreimage 1 a p {0} ∪ affineResiduePreimage 1 (a + 2 * h) p {0}

theorem roughPairResidues_bounded {a h p t : ℕ} (ht : t ∈ roughPairResidues a h p) : t < p := by
  rcases Finset.mem_union.mp ht with ht | ht
  · exact affineResiduePreimage_bounded ht
  · exact affineResiduePreimage_bounded ht

theorem roughPairResidues_card_le_two (a h p : ℕ) (hp : 0 < p) :
    (roughPairResidues a h p).card ≤ 2 := by
  have hs (b : ℕ) : (affineResiduePreimage 1 b p {0}).card = 1 := by
    rw [affineResiduePreimage_card 1 b p hp (Nat.coprime_one_left p) {0}]
    · simp
    · intro t ht
      simpa only [Finset.mem_singleton.mp ht] using hp
  exact (Finset.card_union_le _ _).trans (by rw [hs, hs])

theorem mod_mem_roughPairResidues (a h p t : ℕ) (hp : 0 < p) :
    t % p ∈ roughPairResidues a h p ↔ p ∣ a + t ∨ p ∣ a + t + 2 * h := by
  simp only [roughPairResidues, Finset.mem_union, mod_mem_affineResiduePreimage hp,
    Finset.mem_singleton, one_mul, ← Nat.dvd_iff_mod_eq_zero]
  simp only [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]

theorem roughPairIndexSet_eq_residue_sieve {z : ℝ} (hz : 0 ≤ z) (h a L : ℕ) :
    roughPairIndexSet z h a L = (Finset.range L).filter (fun t =>
      ∀ p ∈ roughSievePrimes z, t % p ∉ roughPairResidues a h p) := by
  classical
  ext t
  simp only [mem_roughPairIndexSet, Finset.mem_filter, Finset.mem_range,
    roughAtReal_iff_sieve_primes hz]
  constructor
  · rintro ⟨ht, ha, hb⟩
    refine ⟨ht, fun p hp hh => ?_⟩
    have hpp := ((mem_roughSievePrimes hz p).mp hp).1.pos
    exact ((mod_mem_roughPairResidues a h p t hpp).mp hh).elim (ha p hp) (hb p hp)
  · rintro ⟨ht, hs⟩
    refine ⟨ht, ?_, ?_⟩ <;> intro p hp hd
    · exact hs p hp ((mod_mem_roughPairResidues a h p t
        ((mem_roughSievePrimes hz p).mp hp).1.pos).mpr (Or.inl hd))
    · exact hs p hp ((mod_mem_roughPairResidues a h p t
        ((mem_roughSievePrimes hz p).mp hp).1.pos).mpr (Or.inr hd))

def roughPairSieveMain (z : ℝ) (h a : ℕ) (lam : Finset ℕ → ℚ) : ℚ :=
  sieveMain (roughSievePrimes z) lam (fun p => ((roughPairResidues a h p).card : ℚ) / p)

def roughPairSieveError (z : ℝ) (lam : Finset ℕ → ℚ) : ℚ :=
  sieveRemainder (roughSievePrimes z) lam (fun _ => 2)

/-- A finite lower bound for the actual rough pairs. No numerical estimate
for the main term or error is assumed or asserted. -/
theorem roughPairIndexSet_weighted_lower {z : ℝ} (hz : 0 ≤ z) (h a L : ℕ)
    (lam : Finset ℕ → ℚ) (hl : SieveLower (roughSievePrimes z) lam) :
    (L : ℚ) * roughPairSieveMain z h a lam - roughPairSieveError z lam ≤
      ((roughPairIndexSet z h a L).card : ℚ) := by
  have hp (p : ℕ) (hmem : p ∈ roughSievePrimes z) : p.Prime :=
    ((mem_roughSievePrimes hz p).mp hmem).1
  have hcop : Set.Pairwise (roughSievePrimes z : Set ℕ) Nat.Coprime := by
    intro p hpp q hqq hne
    exact (Nat.coprime_primes (hp p hpp) (hp q hqq)).mpr hne
  rw [roughPairIndexSet_eq_residue_sieve hz]
  exact interval_weighted_sieve_lower (roughSievePrimes z) (roughPairResidues a h) lam hl
    (fun p hpp => (hp p hpp).pos) hcop (fun _ _ _ ht => roughPairResidues_bounded ht)
    (fun p hpp => roughPairResidues_card_le_two a h p (hp p hpp).pos) L

/-- Direct finite sieve bound for the exact family required by the Mills
theorems, with all endpoint and translation bookkeeping discharged. -/
theorem millsRoughPairs_weighted_lower {β x : ℝ} (hβ : 1 ≤ β) (hx : 0 ≤ x)
    (r h : ℕ) (lam : Finset ℕ → ℚ)
    (hl : SieveLower (roughSievePrimes (millsPaperRoughCutoff β r x)) lam) :
    (millsPairLength β h x : ℚ) *
        roughPairSieveMain (millsPaperRoughCutoff β r x) h (millsIntervalFirst β x) lam -
      roughPairSieveError (millsPaperRoughCutoff β r x) lam ≤
      ((millsRoughPairs β r h x).card : ℚ) := by
  have hz : 0 ≤ millsPaperRoughCutoff β r x :=
    (Real.rpow_nonneg hx _).trans (millsPaperRoughCutoff_ge_power hβ hx r)
  rw [millsRoughPairs_card_eq_indices hx]
  exact roughPairIndexSet_weighted_lower hz h _ _ lam hl

end
end TwinJacobsthal
