import TwinJacobsthal.PrimeCondensation

namespace TwinJacobsthal

theorem PrimeSupport.erase {ps : List ℕ} (hps : PrimeSupport ps) (p : ℕ) :
    PrimeSupport (ps.erase p) :=
  ⟨hps.1.erase p, fun q hq => hps.2 q (List.mem_of_mem_erase hq)⟩

theorem PrimeSupport.atLeastFive {ps : List ℕ} (hps : PrimeSupport ps)
    (h2 : 2 ∉ ps) (h3 : 3 ∉ ps) : ∀ p ∈ ps, 5 ≤ p := by
  intro p hp
  by_contra hn
  have hprime := hps.2 p hp
  have hp2 : p ≠ 2 := by intro he; subst p; exact h2 hp
  have hp3 : p ≠ 3 := by intro he; subst p; exact h3 hp
  interval_cases p <;> norm_num at * <;> revert hprime <;> decide +kernel

/-- Separate supports according to whether 2 and 3 occur. All other primes
are handled by the corresponding covering bound, with no prime-size cutoff. -/
theorem pairedJacobsthal_le_from_small_coverings {ps : List ℕ} {n B : ℕ}
    (hps : PrimeSupport ps) (hlen : ps.length = n)
    (hC0 : ∀ qs : List ℕ, PrimeSupport qs → qs.length = n →
      (∀ p ∈ qs, 5 ≤ p) → maxCover qs + 1 ≤ B)
    (hC1 : ∀ qs : List ℕ, PrimeSupport qs → qs.length + 1 = n →
      (∀ p ∈ qs, 5 ≤ p) → 3 * (maxCover qs + 1) ≤ B)
    (hC2 : ∀ qs : List ℕ, PrimeSupport qs → qs.length + 2 = n →
      (∀ p ∈ qs, 5 ≤ p) → 6 * (maxCover qs + 1) ≤ B) :
    pairedJacobsthal ps.prod ≤ B := by
  by_cases h2 : 2 ∈ ps
  · have hqs := hps.erase 2
    have hn2 : 2 ∉ ps.erase 2 := hps.1.not_mem_erase
    have hl2 := List.length_erase_of_mem h2
    have hp2 := List.length_pos_of_mem h2
    by_cases h3 : 3 ∈ ps.erase 2
    · have hrs := hqs.erase 3
      have hn2' : 2 ∉ (ps.erase 2).erase 3 := fun hh => hn2 (List.mem_of_mem_erase hh)
      have hn3 : 3 ∉ (ps.erase 2).erase 3 := hqs.1.not_mem_erase
      have hl3 := List.length_erase_of_mem h3
      have hp3 := List.length_pos_of_mem h3
      have hprod : ps.prod = 6 * ((ps.erase 2).erase 3).prod := by
        rw [← List.prod_erase h2, ← List.prod_erase h3]
        omega
      rw [hprod, pairedJacobsthal_six hrs hn2' hn3]
      exact hC2 ((ps.erase 2).erase 3) hrs (by omega) (hrs.atLeastFive hn2' hn3)
    · rw [← List.prod_erase h2, pairedJacobsthal_twice_odd hqs hn2]
      have hh := hC1 (ps.erase 2) hqs (by omega) (hqs.atLeastFive hn2 h3)
      omega
  · by_cases h3 : 3 ∈ ps
    · have hqs := hps.erase 3
      have hn2 : 2 ∉ ps.erase 3 := fun hh => h2 (List.mem_of_mem_erase hh)
      have hn3 : 3 ∉ ps.erase 3 := hps.1.not_mem_erase
      have hl3 := List.length_erase_of_mem h3
      have hp3 := List.length_pos_of_mem h3
      rw [← List.prod_erase h3, pairedJacobsthal_three hqs hn2 hn3]
      exact hC1 (ps.erase 3) hqs (by omega) (hqs.atLeastFive hn2 hn3)
    · rw [pairedJacobsthal_eq_maxCover_add_one hps]
      exact hC0 ps hps hlen (hps.atLeastFive h2 h3)

/-- An attained maximum over every squarefree modulus with exactly n factors. -/
def GeneralPairedExact (n J : ℕ) : Prop :=
  (∀ m : ℕ, Squarefree m → m.primeFactors.card = n → pairedJacobsthal m ≤ J) ∧
  ∃ m : ℕ, Squarefree m ∧ m.primeFactors.card = n ∧ pairedJacobsthal m = J

/-- Universal support bounds cover every squarefree modulus in the manuscript. -/
theorem generalPairedExact_of_supports {n J : ℕ}
    (hbound : ∀ ps : List ℕ, PrimeSupport ps → ps.length = n → pairedJacobsthal ps.prod ≤ J)
    (hwitness : ∃ ps : List ℕ, PrimeSupport ps ∧ ps.length = n ∧ pairedJacobsthal ps.prod = J) :
    GeneralPairedExact n J := by
  constructor
  · intro m hm hn
    have hps : PrimeSupport m.primeFactorsList :=
      ⟨hm.nodup_primeFactorsList, fun _ hp => Nat.prime_of_mem_primeFactorsList hp⟩
    have hprod := Nat.prod_primeFactorsList hm.ne_zero
    have hlen : m.primeFactorsList.length = n := by
      have hw := hps.omega
      rw [hprod] at hw
      omega
    simpa only [hprod] using hbound _ hps hlen
  · obtain ⟨ps, hps, hlen, he⟩ := hwitness
    exact ⟨ps.prod, hps.squarefree, hps.omega.trans hlen, he⟩

end TwinJacobsthal
