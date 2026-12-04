import TwinJacobsthal.GoldbachResidual
import Mathlib.Data.Nat.Prime.Infinite

namespace TwinJacobsthal

/-- Adding prime restrictions preserves a vanishing restricted-Goldbach count. -/
theorem goldbachCount_zero_of_dvd {P Q N : ℕ} (hPQ : P ∣ Q)
    (hz : goldbachCount P N = 0) : goldbachCount Q N = 0 := by
  by_contra hn
  obtain ⟨h, hh, hhN, hc⟩ := (goldbachCount_pos_iff Q N).mp (Nat.pos_of_ne_zero hn)
  have hc' : Nat.Coprime (h * (N-h)) (6*P) :=
    Nat.Coprime.of_dvd_right (Nat.mul_dvd_mul_left 6 hPQ) hc
  have := (goldbachCount_pos_iff P N).mpr ⟨h, hh, hhN, hc'⟩
  omega

/-- There is always a new prime avoiding six, the old modulus, and the midpoint. -/
theorem exists_fresh_goldbach_prime {P N : ℕ} (hP : 0 < P) (hN : 2 ≤ N) :
    ∃ p : ℕ, Nat.Prime p ∧ 5 ≤ p ∧ Nat.Coprime p 6 ∧
      Nat.Coprime p P ∧ Nat.Coprime p (N/2) := by
  have hn : 0 < N/2 := by omega
  have hprod : 0 < 6*P*(N/2) := Nat.mul_pos (Nat.mul_pos (by decide) hP) hn
  obtain ⟨p, hpgt, hp⟩ := Nat.exists_infinite_primes (6*P*(N/2)+1)
  have hc : Nat.Coprime p (6*P*(N/2)) := hp.coprime_iff_not_dvd.mpr (by
    intro hd
    have := Nat.le_of_dvd hprod hd
    omega)
  rcases Nat.coprime_mul_iff_right.mp hc with ⟨hc6P, hcn⟩
  rcases Nat.coprime_mul_iff_right.mp hc6P with ⟨hc6, hcP⟩
  have h6 : 6 ≤ 6*P*(N/2) := by nlinarith
  exact ⟨p, hp, by omega, hc6, hcP, hcn⟩

/-- A fresh noncolliding prime increases the actual quotient-factor count by one. -/
theorem noncolliding_count_mul_fresh {P N p : ℕ} (hP : Squarefree P)
    (hN : 2 ≤ N) (hp : Nat.Prime p) (hpP : Nat.Coprime p P)
    (hpn : Nat.Coprime p (N/2)) :
    (p*P / Nat.gcd (p*P) (N/2)).primeFactors.card =
      (P / Nat.gcd P (N/2)).primeFactors.card + 1 := by
  have hn : N/2 ≠ 0 := by omega
  have hs : Squarefree (p*P) := (Nat.squarefree_mul hpP).mpr ⟨hp.squarefree, hP⟩
  have hnotn : p ∉ (N/2).primeFactors := by
    intro hm
    exact (hp.coprime_iff_not_dvd.mp hpn) ((Nat.mem_primeFactors_of_ne_zero hn).mp hm).2
  have hnotP : p ∉ P.primeFactors := by
    intro hm
    exact (hp.coprime_iff_not_dvd.mp hpP)
      ((Nat.mem_primeFactors_of_ne_zero hP.ne_zero).mp hm).2
  rw [Nat.primeFactors_div_gcd hs hn, Nat.primeFactors_div_gcd hP hn,
    Nat.primeFactors_mul hp.ne_zero hP.ne_zero, hp.primeFactors,
    ← Finset.insert_eq, Finset.insert_sdiff_of_not_mem _ hnotn,
    Finset.card_insert_of_not_mem (by
      intro hm
      exact hnotP (Finset.mem_sdiff.mp hm).1)]

/-- One padding step preserves the colliding gcd and vanishing. -/
theorem goldbach_padding_step {P N : ℕ} (hP : Squarefree P)
    (h6 : Nat.Coprime P 6) (hN : 2 ≤ N) (hz : goldbachCount P N = 0) :
    ∃ Q : ℕ, P ∣ Q ∧ Squarefree Q ∧ Nat.Coprime Q 6 ∧
      Nat.gcd Q (N/2) = Nat.gcd P (N/2) ∧
      (Q / Nat.gcd Q (N/2)).primeFactors.card =
        (P / Nat.gcd P (N/2)).primeFactors.card + 1 ∧
      goldbachCount Q N = 0 := by
  obtain ⟨p, hp, _, hp6, hpP, hpn⟩ := exists_fresh_goldbach_prime
    (Nat.pos_of_ne_zero hP.ne_zero) hN
  exact ⟨p*P, Nat.dvd_mul_left P p,
    (Nat.squarefree_mul hpP).mpr ⟨hp.squarefree, hP⟩,
    Nat.coprime_mul_iff_left.mpr ⟨hp6, h6⟩,
    hpn.gcd_mul_left_cancel P,
    noncolliding_count_mul_fresh hP hN hp hpP hpn,
    goldbachCount_zero_of_dvd (Nat.dvd_mul_left P p) hz⟩

/-- Arbitrarily many fresh noncolliding primes can be adjoined. -/
theorem goldbach_padding_add (d : ℕ) {P N : ℕ} (hP : Squarefree P)
    (h6 : Nat.Coprime P 6) (hN : 2 ≤ N) (hz : goldbachCount P N = 0) :
    ∃ Q : ℕ, P ∣ Q ∧ Squarefree Q ∧ Nat.Coprime Q 6 ∧
      Nat.gcd Q (N/2) = Nat.gcd P (N/2) ∧
      (Q / Nat.gcd Q (N/2)).primeFactors.card =
        (P / Nat.gcd P (N/2)).primeFactors.card + d ∧
      goldbachCount Q N = 0 := by
  induction d with
  | zero => exact ⟨P, dvd_refl P, hP, h6, rfl, by omega, hz⟩
  | succ d ih =>
    obtain ⟨Q, hPQ, hQ, hQ6, hg, hk, hzQ⟩ := ih
    obtain ⟨R, hQR, hR, hR6, hgR, hkR, hzR⟩ := goldbach_padding_step hQ hQ6 hN hzQ
    exact ⟨R, dvd_trans hPQ hQR, hR, hR6, hgR.trans hg, by omega, hzR⟩

/-- Padding to a target count retains the original modulus as a divisor. -/
theorem goldbach_padding_to {P N k : ℕ} (hP : Squarefree P)
    (h6 : Nat.Coprime P 6) (hN : 2 ≤ N) (hz : goldbachCount P N = 0)
    (hk : (P / Nat.gcd P (N/2)).primeFactors.card ≤ k) :
    ∃ Q : ℕ, P ∣ Q ∧ Squarefree Q ∧ Nat.Coprime Q 6 ∧
      Nat.gcd Q (N/2) = Nat.gcd P (N/2) ∧
      (Q / Nat.gcd Q (N/2)).primeFactors.card = k ∧ goldbachCount Q N = 0 := by
  obtain ⟨Q, hPQ, hQ, hQ6, hg, hcount, hzQ⟩ :=
    goldbach_padding_add (k - (P / Nat.gcd P (N/2)).primeFactors.card) hP h6 hN hz
  exact ⟨Q, hPQ, hQ, hQ6, hg, by omega, hzQ⟩

/-- The admissible set is unchanged when its count inequality is replaced by equality. -/
theorem goldbachAdmissible_iff_exact_count (k N : ℕ) :
    GoldbachAdmissible k N ↔ N % 2 = 0 ∧ 26 ≤ N ∧
      ∃ P : ℕ, Squarefree P ∧ Nat.Coprime P 6 ∧
        (P / Nat.gcd P (N/2)).primeFactors.card = k ∧ goldbachCount P N = 0 := by
  constructor
  · rintro ⟨he, hN, P, hP, h6, hk, hz⟩
    obtain ⟨Q, _, hQ, hQ6, _, hcount, hzQ⟩ := goldbach_padding_to hP h6 (by omega) hz hk
    exact ⟨he, hN, Q, hQ, hQ6, hcount, hzQ⟩
  · rintro ⟨he, hN, P, hP, h6, hk, hz⟩
    exact ⟨he, hN, P, hP, h6, hk.le, hz⟩

end TwinJacobsthal
