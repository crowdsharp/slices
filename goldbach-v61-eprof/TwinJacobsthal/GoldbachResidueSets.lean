import TwinJacobsthal.AffineResidueCounting
import TwinJacobsthal.GoldbachProgression
import TwinJacobsthal.GoldbachSupportSplit

namespace TwinJacobsthal

def GoldbachSieveSupport (S : Finset ℕ) : Prop := ∀ p ∈ S, Nat.Prime p ∧ 5 ≤ p

theorem GoldbachSieveSupport.mono {S T : Finset ℕ} (hS : GoldbachSieveSupport S)
    (hTS : T ⊆ S) : GoldbachSieveSupport T := fun p hp => hS p (hTS hp)

theorem GoldbachSieveSupport.positive {S : Finset ℕ} (hS : GoldbachSieveSupport S) :
    ∀ p ∈ S, 0 < p := fun p hp => (hS p hp).1.pos

theorem GoldbachSieveSupport.pairwise {S : Finset ℕ} (hS : GoldbachSieveSupport S) :
    Set.Pairwise (S : Set ℕ) Nat.Coprime := by
  intro p hp q hq hpq
  exact (Nat.coprime_primes (hS p hp).1 (hS q hq).1).mpr hpq

theorem goldbachSieveSupport_primeFactors {P : ℕ} (hP : Squarefree P)
    (h6 : Nat.Coprime P 6) : GoldbachSieveSupport P.primeFactors := by
  intro p hp
  exact ⟨((Nat.mem_primeFactors_of_ne_zero hP.ne_zero).mp hp).1,
    goldbach_support_prime_ge_five hP h6 hp⟩

theorem prime_coprime_six_of_ge_five {p : ℕ} (hp : Nat.Prime p) (hp5 : 5 ≤ p) :
    Nat.Coprime p 6 := by
  change Nat.Coprime p (2*3)
  exact Nat.coprime_mul_iff_right.mpr
    ⟨(Nat.coprime_primes hp Nat.prime_two).mpr (by omega),
     (Nat.coprime_primes hp Nat.prime_three).mpr (by omega)⟩

/-- Colliding primes forbid one residue; other eligible primes forbid two. -/
def goldbachLocalWeight (N p : ℕ) : ℕ := if p ∣ N/2 then 1 else 2

def goldbachLocalResidues (N p : ℕ) : Finset ℕ :=
  affineResiduePreimage 6 (goldbachResidue N) p {0, N % p}

theorem goldbachLocalWeight_bounds (N p : ℕ) :
    1 ≤ goldbachLocalWeight N p ∧ goldbachLocalWeight N p ≤ 2 := by
  unfold goldbachLocalWeight
  split <;> omega

theorem goldbachLocalResidues_bounded {N p a : ℕ} (ha : a ∈ goldbachLocalResidues N p) :
    a < p := affineResiduePreimage_bounded ha

/-- Exact local cardinality, including the collision of the two target residues. -/
theorem goldbachLocalResidues_card {N p : ℕ} (he : N % 2 = 0)
    (hp : Nat.Prime p) (hp5 : 5 ≤ p) :
    (goldbachLocalResidues N p).card = goldbachLocalWeight N p := by
  have hcanonical : ∀ a ∈ ({0, N % p} : Finset ℕ), a < p := by
    intro a ha
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl
    · exact hp.pos
    · exact Nat.mod_lt N hp.pos
  rw [goldbachLocalResidues, affineResiduePreimage_card 6 (goldbachResidue N) p hp.pos
    (prime_coprime_six_of_ge_five hp hp5).symm _ hcanonical]
  by_cases hd : p ∣ N/2
  · have hm : N % p = 0 := Nat.mod_eq_zero_of_dvd
      ((goldbach_prime_dvd_iff_midpoint hp hp5 he).mpr hd)
    simp [goldbachLocalWeight, hd, hm]
  · have hm : N % p ≠ 0 := by
      intro hm
      exact hd ((goldbach_prime_dvd_iff_midpoint hp hp5 he).mp (Nat.dvd_of_mod_eq_zero hm))
    simp [goldbachLocalWeight, hd, hm, Ne.symm hm]

theorem goldbachLocalResidues_nonempty {N p : ℕ} (he : N % 2 = 0)
    (hp : Nat.Prime p) (hp5 : 5 ≤ p) : (goldbachLocalResidues N p).Nonempty := by
  apply Finset.card_pos.mp
  rw [goldbachLocalResidues_card he hp hp5]
  have := (goldbachLocalWeight_bounds N p).1
  omega

/-- The canonical local residue sets describe the actual interior-pair divisibility condition. -/
theorem goldbachLocalResidues_hit_iff {N p t : ℕ} (hp : Nat.Prime p)
    (ht : t < goldbachProgressionLength N) :
    t % p ∈ goldbachLocalResidues N p ↔
      p ∣ goldbachProgressionPoint N t * (N-goldbachProgressionPoint N t) := by
  have hx := (goldbachProgressionPoint_interior ht).2.le
  have hl : p ∣ goldbachProgressionPoint N t ↔ goldbachProgressionPoint N t % p = 0 :=
    Nat.dvd_iff_mod_eq_zero
  have hr : p ∣ N-goldbachProgressionPoint N t ↔
      goldbachProgressionPoint N t % p = N % p := (Nat.modEq_iff_dvd' hx).symm
  rw [goldbachLocalResidues, mod_mem_affineResiduePreimage hp.pos, hp.dvd_mul, hl, hr]
  simp only [Finset.mem_insert, Finset.mem_singleton, goldbachProgressionPoint]

theorem goldbachBadPositions_eq_residue_filter {N p : ℕ} (hp : Nat.Prime p) :
    goldbachBadPositions N p = (Finset.range (goldbachProgressionLength N)).filter
      (fun t => t % p ∈ goldbachLocalResidues N p) := by
  apply Finset.filter_congr
  intro t ht
  exact (goldbachLocalResidues_hit_iff hp (Finset.mem_range.mp ht)).symm

end TwinJacobsthal
