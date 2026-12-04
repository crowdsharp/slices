import Goldbach.Basic
import Mathlib.Data.Nat.Sqrt
import Mathlib.Analysis.SpecialFunctions.Pow.Real

namespace Goldbach

private theorem pow_length_le_prod (q : ℕ) (factors : List ℕ)
    (h : ∀ p ∈ factors, q ≤ p) : q ^ factors.length ≤ factors.prod := by
  induction factors with
  | nil => simp
  | cons p ps ih =>
    rw [List.length_cons, List.prod_cons, pow_succ']
    exact Nat.mul_le_mul (h p (by simp)) (ih fun r hr => h r (List.mem_cons_of_mem _ hr))

/-- A lower bound on every prime factor gives a factor cap below the next power. -/
theorem almostPrime_of_rough_lt_pow {r u q : ℕ} (hu : 0 < u) (hq : 0 < q)
    (hsize : u < q ^ (r + 1)) (hrough : ∀ p : ℕ, p.Prime → p ∣ u → q ≤ p) :
    AlmostPrime r u := by
  refine ⟨hu, ?_⟩
  by_contra! hlarge
  have hprod := pow_length_le_prod q u.primeFactorsList
    (fun p hp => hrough p (Nat.prime_of_mem_primeFactorsList hp) (Nat.dvd_of_mem_primeFactorsList hp))
  rw [Nat.prod_primeFactorsList hu.ne'] at hprod
  exact (not_le_of_gt hsize) ((Nat.pow_le_pow_right hq hlarge).trans hprod)

/-- Roughness and the strict cube bound restrict the prime factor list to two entries. -/
theorem almostPrime_two_of_rough_lt_cube {u q : ℕ} (hu : 0 < u) (hq : 0 < q)
    (hcube : u < q ^ 3) (hrough : ∀ p : ℕ, p.Prime → p ∣ u → q ≤ p) :
    AlmostPrime 2 u :=
  almostPrime_of_rough_lt_pow hu hq hcube hrough

theorem ne_sq_of_strict_sq_bracket {u k : ℕ} (hl : k ^ 2 < u) (hh : u < (k + 1) ^ 2) :
    u.sqrt ^ 2 ≠ u := by
  have hr : k = u.sqrt := Nat.eq_sqrt'.2 ⟨hl.le, hh⟩
  simpa only [← hr] using (Nat.ne_of_lt hl)

/-- A factor list of length at most two can repeat a prime only for a perfect square. -/
theorem squarefree_of_almostPrime_two_of_nonsquare {u : ℕ} (h : AlmostPrime 2 u)
    (hns : u.sqrt ^ 2 ≠ u) : Squarefree u := by
  have hlen : u.primeFactorsList.length ≤ 2 := h.2
  have hp := Nat.prod_primeFactorsList h.1.ne'
  apply (Nat.squarefree_iff_nodup_primeFactorsList h.1.ne').2
  cases hf : u.primeFactorsList with
  | nil => simp
  | cons p ps =>
    rw [hf] at hlen hp
    cases ps with
    | nil => simp
    | cons r rs =>
      cases rs with
      | nil =>
        have hne : p ≠ r := by
          intro he
          subst r
          have heq : u = p ^ 2 := by simpa [pow_two] using hp.symm
          exact hns (by rw [heq, Nat.sqrt_eq'])
        simpa using hne
      | cons s ss => simp at hlen

/-- The sieve modulus suffices if it contains every prime below the cube-root cutoff. -/
theorem squarefree_almostPrime_two_of_coprime_lt_cube {u q modulus : ℕ}
    (hu : 0 < u) (hq : 0 < q) (hcube : u < q ^ 3)
    (hmod : ∀ p : ℕ, p.Prime → p < q → p ∣ modulus)
    (hcop : u.Coprime modulus) (hns : u.sqrt ^ 2 ≠ u) :
    Squarefree u ∧ AlmostPrime 2 u := by
  have hrough : ∀ p : ℕ, p.Prime → p ∣ u → q ≤ p := by
    intro p hprime hp
    by_contra! hsmall
    exact (Nat.Prime.not_coprime_iff_dvd.2 ⟨p, hprime, hp, hmod p hprime hsmall⟩) hcop
  have hap := almostPrime_two_of_rough_lt_cube hu hq hcube hrough
  exact ⟨squarefree_of_almostPrime_two_of_nonsquare hap hns, hap⟩

/-- Combine two squarefree P₂ certificates with the coprimality test at their sum. -/
theorem midpoint_goodPair_P2_P2_of_cubeRoot {n a b q modulus : ℕ}
    (ha : 1 < a) (hb : 1 < b) (hsum : a + b = n) (hq : 0 < q)
    (haCube : a < q ^ 3) (hbCube : b < q ^ 3)
    (hmod : ∀ p : ℕ, p.Prime → p < q → p ∣ modulus)
    (haMod : a.Coprime modulus) (hbMod : b.Coprime modulus) (hab : a.Coprime n)
    (haNs : a.sqrt ^ 2 ≠ a) (hbNs : b.sqrt ^ 2 ≠ b) :
    GoodPair n a b ∧ AlmostPrime 2 a ∧ AlmostPrime 2 b ∧ bigOmega (a * b) ≤ 4 := by
  have ha0 : 0 < a := by omega
  have hb0 : 0 < b := by omega
  obtain ⟨haSf, haP₂⟩ := squarefree_almostPrime_two_of_coprime_lt_cube ha0 hq haCube hmod haMod haNs
  obtain ⟨hbSf, hbP₂⟩ := squarefree_almostPrime_two_of_coprime_lt_cube hb0 hq hbCube hmod hbMod hbNs
  have hab' : a.Coprime b := by
    rw [← hsum, add_comm] at hab
    exact Nat.coprime_add_self_right.mp hab
  refine ⟨⟨ha0, hb0, hsum, (Nat.squarefree_mul hab').2 ⟨haSf, hbSf⟩⟩, haP₂, hbP₂, ?_⟩
  rw [bigOmega_mul ha0.ne' hb0.ne']
  exact Nat.add_le_add haP₂.2 hbP₂.2


/-- A modulus whose prime divisors are exactly the primes below the cutoff
gives the two-way form of the manuscript's cube-root criterion. -/
theorem coprime_and_nonsquare_iff_rough_squarefree_almostPrime_two {u q modulus : ℕ}
    (hu : 1 < u) (hq : 0 < q) (hcube : u < q ^ 3)
    (hmod : ∀ p : ℕ, p.Prime → (p ∣ modulus ↔ p < q)) :
    (u.Coprime modulus ∧ u.sqrt ^ 2 ≠ u) ↔
      (∀ p : ℕ, p.Prime → p ∣ u → q ≤ p) ∧ Squarefree u ∧ AlmostPrime 2 u := by
  constructor
  · rintro ⟨hcop, hns⟩
    have hrough : ∀ p : ℕ, p.Prime → p ∣ u → q ≤ p := by
      intro p hp hpu
      by_contra! hsmall
      exact (Nat.Prime.not_coprime_iff_dvd.2 ⟨p, hp, hpu, (hmod p hp).2 hsmall⟩) hcop
    exact ⟨hrough, squarefree_almostPrime_two_of_coprime_lt_cube (by omega) hq hcube
      (fun p hp hlt => (hmod p hp).2 hlt) hcop hns⟩
  · rintro ⟨hrough, hsf, _⟩
    refine ⟨?_, ?_⟩
    · by_contra h
      obtain ⟨p, hp, hpu, hpm⟩ := Nat.Prime.not_coprime_iff_dvd.1 h
      exact (not_lt_of_ge (hrough p hp hpu)) ((hmod p hp).1 hpm)
    · intro hs
      have hne : u.sqrt ≠ 1 := by
        intro he
        rw [he] at hs
        simp at hs
        omega
      obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hne
      apply Nat.squarefree_iff_prime_squarefree.mp hsf p hp
      rw [← hs, pow_two]
      exact mul_dvd_mul hpd hpd


/-- A summand less than the total and sifted below the (r+1)-st root lies in Pᵣ. -/
theorem almostPrime_of_rough_nthRoot {r n u : ℕ} (hu : 0 < u) (hun : u < n)
    (hrough : ∀ p : ℕ, p.Prime → p ∣ u →
      (n : ℝ) ^ (1 / ((r : ℝ) + 1)) ≤ (p : ℝ)) :
    AlmostPrime r u := by
  let z := (n : ℝ) ^ (1 / ((r : ℝ) + 1))
  let q := ⌈z⌉₊
  have hz : 0 < z := Real.rpow_pos_of_pos (by exact_mod_cast (show 0 < n by omega)) _
  have hzq : z ≤ (q : ℝ) := Nat.le_ceil _
  have hq : 0 < q := by exact_mod_cast hz.trans_le hzq
  have hzp : z ^ (r + 1) = (n : ℝ) := by
    dsimp [z]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    push_cast
    have hr : (r : ℝ) + 1 ≠ 0 := by positivity
    rw [one_div_mul_cancel hr, Real.rpow_one]
  have hnp : (n : ℝ) ≤ (q : ℝ) ^ (r + 1) :=
    hzp ▸ pow_le_pow_left₀ hz.le hzq _
  have hup : (u : ℝ) < (q : ℝ) ^ (r + 1) :=
    (show (u : ℝ) < (n : ℝ) by exact_mod_cast hun).trans_le hnp
  exact almostPrime_of_rough_lt_pow hu hq (by exact_mod_cast hup)
    (fun p hp hpu => Nat.ceil_le.mpr (hrough p hp hpu))

end Goldbach
