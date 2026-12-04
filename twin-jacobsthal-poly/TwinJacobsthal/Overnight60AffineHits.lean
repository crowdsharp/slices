import TwinJacobsthal.AffineResidueCounting
import TwinJacobsthal.SelbergOptimizedBound

namespace TwinJacobsthal.Overnight60
open scoped BigOperators
noncomputable section

/-- A residue fiber inside a finite small-prime sieve. -/
def siftedResidueFiber (P : Finset ℕ) (B : ℕ → Finset ℕ) (L q a : ℕ) : Finset ℕ :=
  (Finset.range L).filter fun n => n % q = a ∧ ∀ p ∈ P, n % p ∉ B p

/-- Quotient indices for the affine progression in a residue fiber. -/
def affineSiftedIndices (P : Finset ℕ) (B : ℕ → Finset ℕ) (L q a : ℕ) : Finset ℕ :=
  (Finset.range (L / q + 1)).filter fun t =>
    ∀ p ∈ P, t % p ∉ affineResiduePreimage q a p (B p)

/-- Division by the fiber modulus is injective on its canonical residue class. -/
theorem siftedResidueFiber_div_injOn (P : Finset ℕ) (B : ℕ → Finset ℕ) (L q a : ℕ) :
    Set.InjOn (fun n : ℕ => n / q) (siftedResidueFiber P B L q a) := by
  intro n hn m hm he
  change n / q = m / q at he
  have hn' := (Finset.mem_filter.mp hn).2.1
  have hm' := (Finset.mem_filter.mp hm).2.1
  calc
    n = n % q + q * (n / q) := (Nat.mod_add_div n q).symm
    _ = m % q + q * (m / q) := by rw [hn', hm', he]
    _ = m := Nat.mod_add_div m q

/-- Every sieved member of one residue class has a checked affine quotient index. -/
theorem siftedResidueFiber_image_subset (P : Finset ℕ) (B : ℕ → Finset ℕ) (L q a : ℕ)
    (hP : ∀ p ∈ P, 0 < p) :
    (siftedResidueFiber P B L q a).image (fun n => n / q) ⊆
      affineSiftedIndices P B L q a := by
  intro t ht
  obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp ht
  obtain ⟨hnL, hna, hnP⟩ := Finset.mem_filter.mp hn
  have hL : n < L := Finset.mem_range.mp hnL
  refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, ?_⟩
  · exact lt_of_le_of_lt (Nat.div_le_div_right hL.le) (Nat.lt_succ_self _)
  · intro p hp hh
    have hh' := (mod_mem_affineResiduePreimage (hP p hp) (B p) (n / q)).mp hh
    have he : q * (n / q) + a = n := by
      simpa only [hna, Nat.add_comm] using Nat.mod_add_div n q
    rw [he] at hh'
    exact hnP p hp hh'

theorem siftedResidueFiber_card_le_affine (P : Finset ℕ) (B : ℕ → Finset ℕ) (L q a : ℕ)
    (hP : ∀ p ∈ P, 0 < p) :
    (siftedResidueFiber P B L q a).card ≤ (affineSiftedIndices P B L q a).card := by
  have hi := Finset.card_image_of_injOn (siftedResidueFiber_div_injOn P B L q a)
  rw [← hi]
  exact Finset.card_le_card (siftedResidueFiber_image_subset P B L q a hP)

/-- The large-prime residue fiber inherits the full Selberg remainder. -/
theorem siftedResidueFiber_selberg_bound {P : Finset ℕ}
    (hprime : ∀ p ∈ P, p.Prime) (hfive : ∀ p ∈ P, 5 ≤ p)
    {ξ : ℝ} (hξ : 1 < ξ) (B : ℕ → Finset ℕ)
    (hB : ∀ p ∈ P, ∀ b ∈ B p, b < p) (hcard : ∀ p ∈ P, (B p).card = 2)
    (L q a : ℕ) (hcop : ∀ p ∈ P, Nat.Coprime q p) :
    ((siftedResidueFiber P B L q a).card : ℚ) ≤
      ((L / q + 1 : ℕ) : ℚ) / selbergG2 P ξ + (selbergQ6 P ξ / selbergG2 P ξ) ^ 2 := by
  have hh := selbergPrime_interval_bound hprime hfive hξ
    (fun p => affineResiduePreimage q a p (B p))
    (fun _ _ _ hb => affineResiduePreimage_bounded hb)
    (fun p hp => (affineResiduePreimage_card q a p (hprime p hp).pos (hcop p hp)
      (B p) (hB p hp)).trans (hcard p hp)) (L / q + 1)
  exact (show ((siftedResidueFiber P B L q a).card : ℚ) ≤ (affineSiftedIndices P B L q a).card by
    exact_mod_cast siftedResidueFiber_card_le_affine P B L q a (fun p hp => (hprime p hp).pos)).trans hh

theorem siftedResidueFiber_large_prime_bound {P : Finset ℕ}
    (hprime : ∀ p ∈ P, p.Prime) (hfive : ∀ p ∈ P, 5 ≤ p)
    {ξ : ℝ} (hξ : 1 < ξ) (B : ℕ → Finset ℕ)
    (hB : ∀ p ∈ P, ∀ b ∈ B p, b < p) (hcard : ∀ p ∈ P, (B p).card = 2)
    (L q a : ℕ) (hq : q.Prime) (hlarge : ∀ p ∈ P, p < q) :
    ((siftedResidueFiber P B L q a).card : ℚ) ≤
      ((L / q + 1 : ℕ) : ℚ) / selbergG2 P ξ + (selbergQ6 P ξ / selbergG2 P ξ) ^ 2 := by
  apply siftedResidueFiber_selberg_bound hprime hfive hξ B hB hcard L q a
  intro p hp
  exact (Nat.coprime_primes hq (hprime p hp)).mpr (by have := hlarge p hp; omega)

end
end TwinJacobsthal.Overnight60
