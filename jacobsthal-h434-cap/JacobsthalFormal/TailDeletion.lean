import JacobsthalFormal.Parity
import Mathlib.Data.Nat.GCD.BigOperators

namespace JacobsthalFormal
open JacobsthalLean
open scoped BigOperators

/-- Delete any finite set of distinct primes, bounding every loss using the same base modulus.
    This is the mathematical tail-deletion rule; no sampled starts are assumed. -/
theorem lower_delete_finset (Q n l : ℕ) (S : Finset ℕ) (u : ℕ → ℕ)
    (hp : ∀ p ∈ S, Nat.Prime p) (hc : ∀ p ∈ S, Nat.Coprime p Q)
    (hl : Lower Q n l) (hu : ∀ p ∈ S, Upper Q ((n + p - 1) / p) (u p)) :
    Lower (Q * ∏ p ∈ S, p) n (l - ∑ p ∈ S, u p) := by
  induction S using Finset.induction_on with
  | empty => simpa using hl
  | @insert p S hnot ih =>
    have hpp := hp p (Finset.mem_insert_self _ _)
    have hpc := hc p (Finset.mem_insert_self _ _)
    have hpi : ∀ q ∈ S, Nat.Prime q := fun q hq => hp q (Finset.mem_insert_of_mem hq)
    have hci : ∀ q ∈ S, Nat.Coprime q Q := fun q hq => hc q (Finset.mem_insert_of_mem hq)
    have hui := fun q (hq : q ∈ S) => hu q (Finset.mem_insert_of_mem hq)
    have hi := ih hpi hci hui
    have hcp : Nat.Coprime p (Q * ∏ q ∈ S, q) := by
      apply Nat.coprime_mul_iff_right.mpr
      refine ⟨hpc, Nat.coprime_prod_right_iff.mpr ?_⟩
      intro q hq
      exact (Nat.coprime_primes hpp (hpi q hq)).mpr (by intro he; subst q; exact hnot hq)
    have hup : Upper (Q * ∏ q ∈ S, q) ((n + p - 1) / p) (u p) :=
      upper_divisor_mono (dvd_mul_right Q _) (hu p (Finset.mem_insert_self _ _))
    have hnew := lower_delete p (Q * ∏ q ∈ S, q) n (l - ∑ q ∈ S, u q) (u p)
      hpp hcp hi hup
    simpa [Finset.prod_insert hnot, Finset.sum_insert hnot, Nat.sub_sub,
      Nat.add_comm, Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using hnew

/-- A positive remaining lower count certifies an actual bound after tail deletion. -/
theorem jacobsthal_of_tail {Q n l : ℕ} (S : Finset ℕ) (u : ℕ → ℕ)
    (hp : ∀ p ∈ S, Nat.Prime p) (hc : ∀ p ∈ S, Nat.Coprime p Q)
    (hodd : Odd (Q * ∏ p ∈ S, p))
    (hl : Lower Q n l) (hu : ∀ p ∈ S, Upper Q ((n + p - 1) / p) (u p))
    (hbudget : (∑ p ∈ S, u p) + 1 ≤ l) :
    IsJacobsthalBound (2 * (Q * ∏ p ∈ S, p)) (2 * n) := by
  apply jacobsthal_of_odd_lower hodd
  exact lower_weaken (by omega) (lower_delete_finset Q n l S u hp hc hl hu)

/-- The same certificate applies to every divisor of the enlarged squarefree modulus. -/
theorem jacobsthal_divisor_of_tail {m Q n l : ℕ} (S : Finset ℕ) (u : ℕ → ℕ)
    (hp : ∀ p ∈ S, Nat.Prime p) (hc : ∀ p ∈ S, Nat.Coprime p Q)
    (hodd : Odd (Q * ∏ p ∈ S, p))
    (hl : Lower Q n l) (hu : ∀ p ∈ S, Upper Q ((n + p - 1) / p) (u p))
    (hbudget : (∑ p ∈ S, u p) + 1 ≤ l)
    (hd : m ∣ 2 * (Q * ∏ p ∈ S, p)) : IsJacobsthalBound m (2 * n) :=
  (jacobsthal_of_tail S u hp hc hodd hl hu hbudget).of_dvd hd

/-- Coprimality transfers through a cover of the prime divisors, including prime powers. -/
theorem intCoprime_of_prime_cover {m M : ℕ}
    (hcover : ∀ p, Nat.Prime p → p ∣ m → p ∣ M) {a : ℤ}
    (h : intCoprime a M = true) : intCoprime a m = true := by
  simp only [intCoprime, beq_iff_eq] at *
  apply Nat.coprime_of_dvd'
  intro p hp hpa hpm
  have hd := Nat.dvd_gcd hpa (hcover p hp hpm)
  simpa only [h] using hd

theorem jacobsthal_of_prime_cover {m M G : ℕ}
    (hcover : ∀ p, Nat.Prime p → p ∣ m → p ∣ M)
    (h : IsJacobsthalBound M G) : IsJacobsthalBound m G := by
  refine ⟨h.1, fun a => ?_⟩
  obtain ⟨r, hr, hG, hw⟩ := (coprimeCount_pos_iff M a G).mp (h.2 a)
  exact (coprimeCount_pos_iff m a G).mpr ⟨r, hr, hG, intCoprime_of_prime_cover hcover hw⟩

/-- Prime exponents in the target modulus are irrelevant to the certified tail bound. -/
theorem jacobsthal_prime_cover_of_tail {m Q n l : ℕ} (S : Finset ℕ) (u : ℕ → ℕ)
    (hp : ∀ p ∈ S, Nat.Prime p) (hc : ∀ p ∈ S, Nat.Coprime p Q)
    (hodd : Odd (Q * ∏ p ∈ S, p))
    (hl : Lower Q n l) (hu : ∀ p ∈ S, Upper Q ((n + p - 1) / p) (u p))
    (hbudget : (∑ p ∈ S, u p) + 1 ≤ l)
    (hcover : ∀ p, Nat.Prime p → p ∣ m → p ∣ 2 * (Q * ∏ q ∈ S, q)) :
    IsJacobsthalBound m (2 * n) :=
  jacobsthal_of_prime_cover hcover (jacobsthal_of_tail S u hp hc hodd hl hu hbudget)

end JacobsthalFormal
