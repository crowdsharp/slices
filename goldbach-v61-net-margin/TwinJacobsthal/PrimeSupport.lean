import TwinJacobsthal.Certificates
import Mathlib.Data.Nat.Squarefree

namespace TwinJacobsthal

/-- Distinct-prime support certificates really give squarefree moduli. -/
theorem PrimeSupport.squarefree {ps : List ℕ} (h : PrimeSupport ps) :
    Squarefree ps.prod := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    have hnod := List.nodup_cons.mp h.1
    have hp : p.Prime := h.2 p (by simp)
    have hps : PrimeSupport ps := ⟨hnod.2, fun q hq => h.2 q (by simp [hq])⟩
    have hcop : p.Coprime ps.prod := Nat.coprime_list_prod_right_iff.mpr (by
      intro q hq
      exact (Nat.coprime_primes hp (hps.2 q hq)).mpr (by
        intro heq; apply hnod.1; simpa [heq] using hq))
    exact (Nat.squarefree_mul hcop).mpr ⟨hp.squarefree, ih hps⟩

/-- The listed primes are exactly the prime factors of their product. -/
theorem PrimeSupport.primeFactors {ps : List ℕ} (h : PrimeSupport ps) :
    ps.prod.primeFactors = ps.toFinset := by
  have heq : (∏ p ∈ ps.toFinset, p) = ps.prod := by
    simpa using List.prod_toFinset (fun p : ℕ => p) h.1
  rw [← heq]
  exact Nat.primeFactors_prod (fun p hp => h.2 p (List.mem_toFinset.mp hp))

/-- Therefore the support length is the mathematical omega of the modulus. -/
theorem PrimeSupport.omega {ps : List ℕ} (h : PrimeSupport ps) :
    ps.prod.primeFactors.card = ps.length := by
  rw [h.primeFactors]
  exact List.toFinset_card_of_nodup h.1

/-- For N ≥ 2, the noncolliding list count is exactly omega(P/gcd(P,N/2)). -/
theorem PrimeSupport.noncolliding {ps : List ℕ} (h : PrimeSupport ps)
    {N : ℕ} (hN : 2 ≤ N) :
    (ps.prod / Nat.gcd ps.prod (N / 2)).primeFactors.card = noncollidingCount N ps := by
  have hn : N / 2 ≠ 0 := by omega
  rw [Nat.primeFactors_div_gcd h.squarefree hn, h.primeFactors]
  have heq : ps.toFinset \ (N / 2).primeFactors =
      (ps.filter fun p => (N / 2) % p != 0).toFinset := by
    ext p
    simp only [Finset.mem_sdiff, List.mem_toFinset, List.mem_filter, bne_iff_ne]
    constructor
    · rintro ⟨hp, hnmem⟩
      refine ⟨hp, ?_⟩
      intro hmod
      apply hnmem
      exact (Nat.mem_primeFactors_of_ne_zero hn).mpr ⟨h.2 p hp, Nat.dvd_of_mod_eq_zero hmod⟩
    · rintro ⟨hp, hmod⟩
      refine ⟨hp, ?_⟩
      intro hmem
      exact hmod (Nat.mod_eq_zero_of_dvd ((Nat.mem_primeFactors_of_ne_zero hn).mp hmem).2)
  rw [heq]
  exact List.toFinset_card_of_nodup (h.1.filter _)

/-- Every certificate has the squarefreeness, vanishing, and noncolliding omega
asserted in Table 4, with the quotient definition rather than just a list count. -/
theorem GoldbachWitness.sound {k N : ℕ} {ps : List ℕ} (h : GoldbachWitness k N ps) :
    Squarefree ps.prod ∧
    (ps.prod / Nat.gcd ps.prod (N / 2)).primeFactors.card = k ∧
    goldbachCount ps.prod N = 0 := by
  exact ⟨h.2.2.1.squarefree,
    (h.2.2.1.noncolliding (by have := h.2.1; omega)).trans h.2.2.2.2.1,
    h.2.2.2.2.2⟩


/-- Supports using only primes at least five are coprime to six. -/
theorem PrimeSupport.coprime_six {ps : List ℕ} (h : PrimeSupport ps)
    (h5 : ∀ p ∈ ps, 5 ≤ p) : Nat.Coprime ps.prod 6 := by
  apply Nat.coprime_list_prod_left_iff.mpr
  intro p hp
  have hpPrime := h.2 p hp
  have hp5 := h5 p hp
  have h2 : Nat.Coprime p 2 := (Nat.coprime_primes hpPrime Nat.prime_two).mpr (by omega)
  have h3 : Nat.Coprime p 3 := (Nat.coprime_primes hpPrime Nat.prime_three).mpr (by omega)
  exact (Nat.coprime_mul_iff_right).mpr ⟨h2, h3⟩

/-- Membership in the set whose supremum defines J(k). -/
def GoldbachAdmissible (k N : ℕ) : Prop :=
  N % 2 = 0 ∧ 26 ≤ N ∧ ∃ P : ℕ, Squarefree P ∧ Nat.Coprime P 6 ∧
    (P / Nat.gcd P (N / 2)).primeFactors.card ≤ k ∧ goldbachCount P N = 0

theorem GoldbachWitness.admissible {k N : ℕ} {ps : List ℕ}
    (h : GoldbachWitness k N ps) : GoldbachAdmissible k N := by
  obtain ⟨hsq, hk, hg⟩ := h.sound
  exact ⟨h.1, h.2.1, ps.prod, hsq,
    h.2.2.1.coprime_six h.2.2.2.1, Nat.le_of_eq hk, hg⟩

theorem goldbach_admissible_2 : GoldbachAdmissible 2 46 := goldbachWitness2.admissible
theorem goldbach_admissible_3 : GoldbachAdmissible 3 58 := goldbachWitness3.admissible
theorem goldbach_admissible_4 : GoldbachAdmissible 4 94 := goldbachWitness4.admissible
theorem goldbach_admissible_5 : GoldbachAdmissible 5 118 := goldbachWitness5.admissible
theorem goldbach_admissible_6 : GoldbachAdmissible 6 166 := goldbachWitness6.admissible
theorem goldbach_admissible_7 : GoldbachAdmissible 7 184 := goldbachWitness7.admissible
theorem goldbach_admissible_8 : GoldbachAdmissible 8 232 := goldbachWitness8.admissible
theorem goldbach_admissible_9 : GoldbachAdmissible 9 262 := goldbachWitness9.admissible
theorem goldbach_admissible_10 : GoldbachAdmissible 10 326 := goldbachWitness10.admissible
theorem goldbach_admissible_11 : GoldbachAdmissible 11 362 := goldbachWitness11.admissible

/-- A concrete modulus with n prime factors forces the indicated universal lower bound. -/
def GeneralPairedLower (n gap : ℕ) : Prop :=
  ∃ m : ℕ, Squarefree m ∧ m.primeFactors.card = n ∧
    ∀ L, PairedBound m L → gap ≤ L

theorem generalPairedLower1 : GeneralPairedLower 1 3 := by
  refine ⟨pairedSupport1.prod, pairedSupport1_valid.squarefree, ?_, ?_⟩
  · exact pairedSupport1_valid.omega.trans pairedSupport1_length
  · rw [pairedSupport1_product]
    exact pairedLower1

theorem generalPairedLower2 : GeneralPairedLower 2 9 := by
  refine ⟨pairedSupport2.prod, pairedSupport2_valid.squarefree, ?_, ?_⟩
  · exact pairedSupport2_valid.omega.trans pairedSupport2_length
  · rw [pairedSupport2_product]
    exact pairedLower2

theorem generalPairedLower4 : GeneralPairedLower 4 33 := by
  refine ⟨pairedSupport4.prod, pairedSupport4_valid.squarefree, ?_, ?_⟩
  · exact pairedSupport4_valid.omega.trans pairedSupport4_length
  · rw [pairedSupport4_product]
    exact pairedLower4

theorem generalPairedLower5 : GeneralPairedLower 5 75 := by
  refine ⟨pairedSupport5.prod, pairedSupport5_valid.squarefree, ?_, ?_⟩
  · exact pairedSupport5_valid.omega.trans pairedSupport5_length
  · rw [pairedSupport5_product]
    exact pairedLower5

theorem generalPairedLower8 : GeneralPairedLower 8 270 := by
  refine ⟨pairedSupport8.prod, pairedSupport8_valid.squarefree, ?_, ?_⟩
  · exact pairedSupport8_valid.omega.trans pairedSupport8_length
  · rw [pairedSupport8_product]
    exact pairedLower8

theorem generalPairedLower9 : GeneralPairedLower 9 378 := by
  refine ⟨pairedSupport9.prod, pairedSupport9_valid.squarefree, ?_, ?_⟩
  · exact pairedSupport9_valid.omega.trans pairedSupport9_length
  · rw [pairedSupport9_product]
    exact pairedLower9

theorem generalPairedLower10 : GeneralPairedLower 10 462 := by
  refine ⟨pairedSupport10.prod, pairedSupport10_valid.squarefree, ?_, ?_⟩
  · exact pairedSupport10_valid.omega.trans pairedSupport10_length
  · rw [pairedSupport10_product]
    exact pairedLower10

theorem generalPairedLower11 : GeneralPairedLower 11 630 := by
  refine ⟨pairedSupport11.prod, pairedSupport11_valid.squarefree, ?_, ?_⟩
  · exact pairedSupport11_valid.omega.trans pairedSupport11_length
  · rw [pairedSupport11_product]
    exact pairedLower11

theorem generalPairedLower12 : GeneralPairedLower 12 780 := by
  refine ⟨pairedSupport12.prod, pairedSupport12_valid.squarefree, ?_, ?_⟩
  · exact pairedSupport12_valid.omega.trans pairedSupport12_length
  · rw [pairedSupport12_product]
    exact pairedLower12

theorem generalPairedLower13 : GeneralPairedLower 13 960 := by
  refine ⟨pairedSupport13.prod, pairedSupport13_valid.squarefree, ?_, ?_⟩
  · exact pairedSupport13_valid.omega.trans pairedSupport13_length
  · rw [pairedSupport13_product]
    exact pairedLower13

end TwinJacobsthal
