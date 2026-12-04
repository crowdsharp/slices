import Subcubic.SubcubicWeightApplication
import Oppermann.PublishedSieveInputs

/-! Prime-set versions of the published linear-sieve objects. The odd-prime
specialization has Q empty, rather than putting 2 into the exceptional set. -/
namespace Subcubic
open Oppermann
open scoped BigOperators

noncomputable def sievePrimeWindow (P : Set ℕ) (u z : ℝ) : Finset ℕ := by
  classical
  exact (primeWindow u z).filter (fun p => p ∈ P)

noncomputable def primeSetProduct (P : Set ℕ) (z : ℝ) : ℕ :=
  ∏ p ∈ sievePrimeWindow P 0 z, p

noncomputable def primeSetDensity (P : Set ℕ) (z : ℝ) : ℝ :=
  ∏ p ∈ sievePrimeWindow P 0 z, (1-1/(p : ℝ))

noncomputable def primeSetSifted (P : Set ℕ) (A : Finset ℕ) (z : ℝ) : Finset ℕ := by
  classical
  exact A.filter (fun a => Nat.Coprime a (primeSetProduct P z))

noncomputable def primeSetRemainderDivisors (P : Set ℕ) (z D : ℝ) : Finset ℕ := by
  classical
  exact (primeSetProduct P z).divisors.filter (fun d => (d : ℝ) < D)

def PrimeSetAdmissibleAt (P : Set ℕ) (Q : Finset ℕ) (ε z : ℝ) : Prop :=
  ∀ u : ℝ, 1 < u → u < z →
    (∏ p ∈ (sievePrimeWindow P u z \ Q), (1-1/(p : ℝ))⁻¹) <
      (1+ε)*Real.log z/Real.log u

def oddPrimeUniverse : Set ℕ := {p | Odd p}

theorem primeSetProduct_pos (P : Set ℕ) (z : ℝ) : 0 < primeSetProduct P z := by
  classical
  apply Finset.prod_pos
  intro p hp
  exact (mem_primeWindow.mp (Finset.mem_filter.mp hp).1).1.pos

theorem primeSetDensity_pos (P : Set ℕ) (z : ℝ) : 0 < primeSetDensity P z := by
  classical
  apply Finset.prod_pos
  intro p hp
  have hp1 : (1 : ℝ) < p := by
    exact_mod_cast (mem_primeWindow.mp (Finset.mem_filter.mp hp).1).1.one_lt
  exact sub_pos.mpr ((div_lt_one (by linarith : (0 : ℝ)<p)).mpr hp1)

theorem oddPrimeWindow_eq_sdiff_two (u z : ℝ) :
    sievePrimeWindow oddPrimeUniverse u z = primeWindow u z \ {2} := by
  ext p
  simp only [sievePrimeWindow, Finset.mem_filter, oddPrimeUniverse, Set.mem_setOf_eq,
    Finset.mem_sdiff, Finset.mem_singleton]
  constructor
  · rintro ⟨hp,ho⟩
    refine ⟨hp,?_⟩
    intro he
    subst p
    obtain ⟨k,hk⟩ := ho
    omega
  · rintro ⟨hp,hp2⟩
    exact ⟨hp, Nat.odd_iff.mpr ((mem_primeWindow.mp hp).1.eq_two_or_odd.resolve_left hp2)⟩

theorem oddPrimeWindow_zero_eq (z : ℝ) :
    sievePrimeWindow oddPrimeUniverse 0 z = primeWindow 3 z := by
  rw [oddPrimeWindow_eq_sdiff_two, primeWindow_sdiff_two_below_three (by norm_num)]

theorem odd_prime_density_twice {z : ℝ} (hz : 2 < z) :
    primeSetDensity oddPrimeUniverse z = 2*sieveDensity z := by
  have h2 : 2 ∈ primeWindow 0 z := mem_primeWindow.mpr ⟨Nat.prime_two,by norm_num,hz⟩
  have he := Finset.prod_erase_mul (primeWindow 0 z) (fun p : ℕ => (1-1/(p : ℝ))) h2
  rw [primeSetDensity, oddPrimeWindow_eq_sdiff_two, Finset.sdiff_singleton_eq_erase]
  change _ = 2*(∏ p ∈ primeWindow 0 z, (1-1/(p : ℝ)))
  norm_num at he
  simp only [one_div]
  linarith only [he]

theorem odd_prime_sifted_eq {A : Finset ℕ} (hA : ∀ a ∈ A, Odd a) (z : ℝ) :
    primeSetSifted oddPrimeUniverse A z = siftedSet A z := by
  ext a
  simp only [primeSetSifted, siftedSet, Finset.mem_filter]
  constructor
  · rintro ⟨ha,hs⟩
    refine ⟨ha,?_⟩
    apply (sifted_iff_coprime_odd_product (hA a ha)).mpr
    simpa only [primeSetProduct, oddPrimeWindow_zero_eq] using hs
  · rintro ⟨ha,hs⟩
    refine ⟨ha,?_⟩
    simpa only [primeSetProduct, oddPrimeWindow_zero_eq] using
      (sifted_iff_coprime_odd_product (hA a ha)).mp hs

theorem odd_prime_admissible_iff {ε z : ℝ} :
    PrimeSetAdmissibleAt oddPrimeUniverse ∅ ε z ↔ SieveAdmissibleAt {2} ε z := by
  simp only [PrimeSetAdmissibleAt, SieveAdmissibleAt, excludedMertensProduct,
    Finset.sdiff_empty, oddPrimeWindow_eq_sdiff_two]

theorem odd_prime_admissible_of_partial_mertens {Z ε z : ℝ}
    (hpartial : PartialMertensInput Z ε) (hZ : 3 < Z) (hε : 0 ≤ ε) (hz : Z ≤ z) :
    PrimeSetAdmissibleAt oddPrimeUniverse ∅ ε z :=
  odd_prime_admissible_iff.mpr (admissible_two_of_partial_mertens hpartial hZ hε hz)

theorem primeSet_remainder_mem {P : Set ℕ} {z D : ℝ} {d : ℕ} :
    d ∈ primeSetRemainderDivisors P z D ↔ d ∣ primeSetProduct P z ∧ (d : ℝ)<D := by
  rw [primeSetRemainderDivisors, Finset.mem_filter, Nat.mem_divisors]
  constructor
  · rintro ⟨⟨hd,_⟩,hD⟩
    exact ⟨hd,hD⟩
  · rintro ⟨hd,hD⟩
    exact ⟨⟨hd,(primeSetProduct_pos P z).ne'⟩,hD⟩

theorem odd_prime_product_odd (z : ℝ) : Odd (primeSetProduct oddPrimeUniverse z) := by
  classical
  unfold primeSetProduct
  apply Finset.prod_induction _ Odd (fun _ _ ha hb => ha.mul hb) (by decide : Odd (1 : ℕ))
  intro p hp
  exact (Finset.mem_filter.mp hp).2

theorem primeSet_product_squarefree (P : Set ℕ) (z : ℝ) :
    Squarefree (primeSetProduct P z) := by
  classical
  exact prime_finset_product_squarefree (fun _ hp =>
    (mem_primeWindow.mp (Finset.mem_filter.mp hp).1).1)

theorem odd_prime_remainder_properties {z D : ℝ} {d : ℕ}
    (hd : d ∈ primeSetRemainderDivisors oddPrimeUniverse z D) :
    1 ≤ d ∧ (d : ℝ) ≤ D ∧ Odd d ∧ Squarefree d := by
  obtain ⟨hdv,hdD⟩ := primeSet_remainder_mem.mp hd
  exact ⟨Nat.pos_of_dvd_of_pos hdv (primeSetProduct_pos _ _),hdD.le,
    Odd.of_dvd_nat (odd_prime_product_odd z) hdv,
    Squarefree.squarefree_of_dvd hdv (primeSet_product_squarefree _ _)⟩

theorem primeSet_product_dvd_sieveProduct (P : Set ℕ) (z : ℝ) :
    primeSetProduct P z ∣ sieveProduct z := by
  classical
  apply Finset.prod_dvd_prod_of_subset
  exact Finset.filter_subset _ _

theorem prime_coprime_primeSet_remainder {P : Set ℕ} {p d : ℕ} {z D : ℝ}
    (hp : p.Prime) (hzp : z ≤ p) (hd : d ∈ primeSetRemainderDivisors P z D) :
    Nat.Coprime p d :=
  (prime_coprime_sieveProduct hp hzp).of_dvd_right
    ((primeSet_remainder_mem.mp hd).1.trans (primeSet_product_dvd_sieveProduct P z))

end Subcubic
