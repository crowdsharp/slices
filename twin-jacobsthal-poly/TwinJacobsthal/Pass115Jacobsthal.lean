import TwinJacobsthal.Pass115Family

set_option maxHeartbeats 2000000
namespace TwinJacobsthal.Pass115
open Goldbach.ArithmeticSupports Pass112
noncomputable section

/-- The residue theorem gives simultaneous coprimality for all integer
translations, including coincident forbidden residues. -/
theorem simultaneous_coprime_seeded {z k : ℝ} (hz : 19 ≤ z)
    (hk : 4 ≤ k) (hd : 6496/225 < cubicDenominator k) {ps : List ℕ}
    (hps : PrimeSupport ps) (hs : ∀ p ∈ ps, p ∈ roughPrimes ⌈z⌉₊) (a b : ℤ) :
    ∃ q : ℕ, 1 ≤ q ∧ q ≤ seededLength z k ∧ PairGood ps.prod (a+q) (b+q) := by
  let B : ℕ → Finset ℕ := fun p => {forbiddenResidue p (a+1),forbiddenResidue p (b+1)}
  have hc : ∀ p ∈ roughPrimes ⌈z⌉₊, ∀ r ∈ B p, r < p := by
    intro p hp r hr
    have hpos : 0 < p := by have := (mem_roughPrimes.mp hp).2.1; omega
    simp only [B,Finset.mem_insert,Finset.mem_singleton] at hr
    rcases hr with rfl | rfl
    · exact forbiddenResidue_lt hpos _
    · exact forbiddenResidue_lt hpos _
  have hcard : ∀ p ∈ roughPrimes ⌈z⌉₊, (B p).card ≤ 2 := by
    intro p _
    simpa only [B,Finset.card_singleton] using
      Finset.card_insert_le (forbiddenResidue p (a+1)) {forbiddenResidue p (b+1)}
  obtain ⟨t,ht,havoid⟩ := exists_survivor_seeded hz hk hd B hc hcard
  refine ⟨t+1,by omega,by omega,?_⟩
  constructor
  · apply (gcd_primeProduct_eq_one_iff hps _).mpr
    intro p hp hdv
    have he : a+((t+1:ℕ):ℤ) = (a+1)+(t:ℤ) := by push_cast; ring
    rw [he] at hdv
    apply havoid p (hs p hp)
    simp only [B,Finset.mem_insert,Finset.mem_singleton]
    exact Or.inl (divisor_forces_residue hdv)
  · apply (gcd_primeProduct_eq_one_iff hps _).mpr
    intro p hp hdv
    have he : b+((t+1:ℕ):ℤ) = (b+1)+(t:ℤ) := by push_cast; ring
    rw [he] at hdv
    apply havoid p (hs p hp)
    simp only [B,Finset.mem_insert,Finset.mem_singleton]
    exact Or.inr (divisor_forces_residue hdv)

theorem paired_bound_seeded {z k : ℝ} (hz : 19 ≤ z)
    (hk : 4 ≤ k) (hd : 6496/225 < cubicDenominator k) {ps : List ℕ}
    (hps : PrimeSupport ps) (hs : ∀ p ∈ ps, p ∈ roughPrimes ⌈z⌉₊) :
    PairedBound ps.prod (seededLength z k) := by
  refine ⟨by unfold seededLength; omega,?_⟩
  intro a b _
  exact simultaneous_coprime_seeded hz hk hd hps hs a b

theorem paired_bound_seeded_six {z k : ℝ} (hz : 19 ≤ z)
    (hk : 4 ≤ k) (hd : 6496/225 < cubicDenominator k) {ps : List ℕ}
    (hps : PrimeSupport ps) (hs : ∀ p ∈ ps, p ∈ roughPrimes ⌈z⌉₊) :
    PairedBound (6*ps.prod) (6*seededLength z k) := by
  have h2 : 2 ∉ ps := by intro h; have := (mem_roughPrimes.mp (hs 2 h)).2.1; omega
  have h3 : 3 ∉ ps := by intro h; have := (mem_roughPrimes.mp (hs 3 h)).2.1; omega
  have hb3 := pairedBound_insert_prime hps h2 Nat.prime_three h3 (paired_bound_seeded hz hk hd hps hs)
  have h2' : 2 ∉ 3::ps := by simp [h2]
  have hb6 := pairedBound_insert_prime (hps.cons_prime Nat.prime_three h3) h2'
    Nat.prime_two h2' hb3
  simp only [List.prod_cons] at hb6
  convert hb6 using 1 <;> omega

theorem pairedJacobsthal_seeded_six {z k : ℝ} (hz : 19 ≤ z)
    (hk : 4 ≤ k) (hd : 6496/225 < cubicDenominator k) {ps : List ℕ}
    (hps : PrimeSupport ps) (hs : ∀ p ∈ ps, p ∈ roughPrimes ⌈z⌉₊) :
    pairedJacobsthal (6*ps.prod) ≤ 6*seededLength z k := by
  have h2 : 2 ∉ ps := by intro h; have := (mem_roughPrimes.mp (hs 2 h)).2.1; omega
  have h3 : 3 ∉ ps := by intro h; have := (mem_roughPrimes.mp (hs 3 h)).2.1; omega
  rw [pairedJacobsthal_six hps h2 h3]
  exact Nat.mul_le_mul_left 6 ((pairedExact_maxCover_add_one hps).2 _ (paired_bound_seeded hz hk hd hps hs))

theorem twinJacobsthal_seeded_six {z k : ℝ} (hz : 19 ≤ z)
    (hk : 4 ≤ k) (hd : 6496/225 < cubicDenominator k) {ps : List ℕ}
    (hps : PrimeSupport ps) (hs : ∀ p ∈ ps, p ∈ roughPrimes ⌈z⌉₊) :
    twinJacobsthal (6*ps.prod) ≤ 6*seededLength z k := by
  have hb := twin_intervalBound_of_pairedBound (paired_bound_seeded_six hz hk hd hps hs)
  exact (intervalLength_exact ⟨_,hb⟩).2 _ hb

end
end TwinJacobsthal.Pass115
