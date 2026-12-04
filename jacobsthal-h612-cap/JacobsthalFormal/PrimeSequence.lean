import JacobsthalFormal.FunctionProperties
import Mathlib.Data.Nat.Nth
import Mathlib.Data.Nat.PrimeFin

namespace JacobsthalFormal
open JacobsthalLean
open scoped BigOperators

/-- The prime sequence is zero-indexed: primeAt 0 = 2. -/
noncomputable def primeAt (i : ℕ) : ℕ := Nat.nth Nat.Prime i

theorem primeAt_prime (i : ℕ) : Nat.Prime (primeAt i) :=
  Nat.nth_mem_of_infinite Nat.infinite_setOf_prime i

theorem primeAt_strictMono : StrictMono primeAt :=
  Nat.nth_strictMono Nat.infinite_setOf_prime

theorem primeAt_count (i : ℕ) : Nat.count Nat.Prime (primeAt i) = i :=
  Nat.count_nth_of_infinite Nat.infinite_setOf_prime i

theorem primeAt_of_prime {p : ℕ} (hp : Nat.Prime p) :
    primeAt (Nat.count Nat.Prime p) = p := Nat.nth_count hp

theorem primeAt_zero : primeAt 0 = 2 := by
  have h := primeAt_of_prime Nat.prime_two
  have hc : Nat.count Nat.Prime 2 = 0 := by decide +kernel
  simpa only [hc] using h

noncomputable def prefixPrimes (x : ℕ) : Finset ℕ := (Finset.range x).image primeAt
noncomputable def oddPrefixPrimes (x : ℕ) : Finset ℕ := (prefixPrimes x).erase 2
noncomputable def oddPrimorial (x : ℕ) : ℕ := ∏ p ∈ oddPrefixPrimes x, p
noncomputable def primorial (x : ℕ) : ℕ := ∏ p ∈ prefixPrimes x, p

theorem mem_prefixPrimes {x p : ℕ} :
    p ∈ prefixPrimes x ↔ Nat.Prime p ∧ Nat.count Nat.Prime p < x := by
  constructor
  · intro hp
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hp
    exact ⟨primeAt_prime i, by simpa [primeAt_count] using Finset.mem_range.mp hi⟩
  · rintro ⟨hp, hc⟩
    exact Finset.mem_image.mpr ⟨Nat.count Nat.Prime p, Finset.mem_range.mpr hc, primeAt_of_prime hp⟩

theorem mem_oddPrefixPrimes {x p : ℕ} :
    p ∈ oddPrefixPrimes x ↔ p ≠ 2 ∧ Nat.Prime p ∧ Nat.count Nat.Prime p < x := by
  simp only [oddPrefixPrimes, Finset.mem_erase, mem_prefixPrimes]

theorem oddPrimorial_pos (x : ℕ) : 0 < oddPrimorial x := by
  apply Finset.prod_pos
  intro p hp
  exact (mem_oddPrefixPrimes.mp hp).2.1.pos

theorem oddPrimorial_odd (x : ℕ) : Odd (oddPrimorial x) := by
  apply Finset.prod_induction
  · intro a b ha hb
    exact ha.mul hb
  · exact odd_one
  · intro p hp
    have h := mem_oddPrefixPrimes.mp hp
    exact h.2.1.odd_of_ne_two h.1

theorem prime_dvd_oddPrimorial {x p : ℕ} (hp : Nat.Prime p) :
    p ∣ oddPrimorial x ↔ p ∈ oddPrefixPrimes x := by
  rw [oddPrimorial, hp.prime.dvd_finset_prod_iff]
  constructor
  · rintro ⟨q, hq, hpq⟩
    have he : p = q := (Nat.dvd_prime (mem_oddPrefixPrimes.mp hq).2.1).mp hpq |>.resolve_left hp.ne_one
    simpa only [he] using hq
  · intro h
    exact ⟨p, h, dvd_rfl⟩

theorem primorial_parity {x : ℕ} (hx : 0 < x) : primorial x = 2 * oddPrimorial x := by
  have h2 : 2 ∈ prefixPrimes x := by
    apply Finset.mem_image.mpr
    exact ⟨0, Finset.mem_range.mpr hx, primeAt_zero⟩
  exact (Finset.mul_prod_erase (prefixPrimes x) id h2).symm

theorem prefixPrimes_card (x : ℕ) : (prefixPrimes x).card = x := by
  rw [prefixPrimes, Finset.card_image_of_injective _ primeAt_strictMono.injective,
    Finset.card_range]

theorem prefixPrimes_succ (x : ℕ) :
    prefixPrimes (x + 1) = insert (primeAt x) (prefixPrimes x) := by
  simp only [prefixPrimes, Finset.range_add_one, Finset.image_insert]

theorem primeAt_not_mem_prefix (x : ℕ) : primeAt x ∉ prefixPrimes x := by
  simp only [mem_prefixPrimes, primeAt_count, lt_self_iff_false, and_false, not_false_eq_true]

theorem primeAt_ne_two {x : ℕ} (hx : 0 < x) : primeAt x ≠ 2 := by
  have hl := primeAt_strictMono hx
  rw [primeAt_zero] at hl
  omega

theorem oddPrimorial_one : oddPrimorial 1 = 1 := by
  simp [oddPrimorial, oddPrefixPrimes, prefixPrimes, primeAt_zero]

theorem oddPrimorial_succ {x : ℕ} (hx : 0 < x) :
    oddPrimorial (x + 1) = primeAt x * oddPrimorial x := by
  have hnot : primeAt x ∉ (prefixPrimes x).erase 2 := by
    intro h
    exact primeAt_not_mem_prefix x (Finset.mem_of_mem_erase h)
  simp only [oddPrimorial, oddPrefixPrimes, prefixPrimes_succ,
    Finset.erase_insert_of_ne (primeAt_ne_two hx), Finset.prod_insert hnot]

theorem primeAt_coprime_oddPrimorial (x : ℕ) : Nat.Coprime (primeAt x) (oddPrimorial x) := by
  apply (primeAt_prime x).coprime_iff_not_dvd.mpr
  intro hd
  have hm := (prime_dvd_oddPrimorial (primeAt_prime x)).mp hd
  have hc := (mem_oddPrefixPrimes.mp hm).2.2
  rw [primeAt_count] at hc
  omega

theorem oddPrimorial_dvd {x y : ℕ} (hxy : x ≤ y) : oddPrimorial x ∣ oddPrimorial y := by
  apply Finset.prod_dvd_prod_of_subset
  intro p hp
  have h := mem_oddPrefixPrimes.mp hp
  exact mem_oddPrefixPrimes.mpr ⟨h.1, h.2.1, h.2.2.trans_le hxy⟩

end JacobsthalFormal
