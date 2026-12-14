/-
The Carmichael ladder checker and its prime-forcing proofs are adapted from
Tyler B. Hughes, https://github.com/mathdiscoveries/carmichael-totient/
at 9159d56a1a6c0ef82ecb47a29864184173100ff4 (Apache-2.0).
Copyright headers are preserved in the bundled source.
-/
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Ring.Parity
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Totient
import Mathlib.Data.Real.Basic
import Mathlib.Data.ZMod.Units
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Ring

section Lemma72

/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Authors: Tyler B. Hughes
-/
/-!
# Core Definitions and Ford's Lemma 7.2 for Carmichael's Totient Conjecture

Formalizes:
- `IsCarmichaelCounterexample x`: `x > 0` is the unique preimage of `φ(x)`, i.e., `A(φ(x)) = 1`.
- `rad n`: the squarefree kernel `s(n) = ∏ p ∈ n.primeFactors, p`.
- Fact 1 (`totient_even_of_ge_three`): `3 ≤ n → Even (Nat.totient n)`.
- Fact 2 (`totient_two_mul_odd`): `Odd n → Nat.totient (2 * n) = Nat.totient n`.
- Corollary (`four_dvd_counterexample`): `IsCarmichaelCounterexample x → 4 ∣ x`.
- Step 0 (`totient_div_of_dvd_div_rad`): properties of `e ∣ w / rad w`.
- Step 1 (`prime_dvd_of_ford_7_2`): `P = 1 + e * φ(d)` prime implies `P ∣ x`.
- Step 2 (`prime_sq_dvd_of_ford_7_2`): `P ∣ x` and all primes of `P - 1` divide `x` implies `P^2 ∣ x`.
- Full Ford Lemma 7.2 (`ford_lemma_7_2`): `P^2 ∣ x`.
-/

namespace CarmichaelTotient

/-- `x` is a **Carmichael totient counterexample** if `x > 0` and `x` is the unique
natural number with Euler totient equal to `φ(x)` (equivalently `A(φ(x)) = 1`). -/
def IsCarmichaelCounterexample (x : ℕ) : Prop :=
  0 < x ∧ ∀ y : ℕ, Nat.totient y = Nat.totient x → y = x

/-- The squarefree kernel (radical) `s(n) = ∏_{p ∣ n} p`, i.e., the product of
the distinct prime factors of `n`. -/
def rad (n : ℕ) : ℕ :=
  ∏ p ∈ n.primeFactors, p

/-- **Fact 1**: `φ(n)` is even for every `n ≥ 3`. -/
theorem totient_even_of_ge_three {n : ℕ} (hn : 3 ≤ n) : Even (Nat.totient n) :=
  Nat.totient_even (by omega)

/-- **Fact 2**: For odd `n`, `φ(2 * n) = φ(n)`. -/
theorem totient_two_mul_odd {n : ℕ} (hn : Odd n) : Nat.totient (2 * n) = Nat.totient n := by
  have hcop : Nat.Coprime 2 n := by
    rw [Nat.coprime_two_left]
    exact hn
  rw [Nat.totient_mul hcop, Nat.totient_two, one_mul]

/-- **Corollary**: Every Carmichael totient counterexample is divisible by `4`. -/
theorem four_dvd_counterexample {x : ℕ} (hx : IsCarmichaelCounterexample x) : 4 ∣ x := by
  by_cases hodd : Odd x
  · have heq : Nat.totient (2 * x) = Nat.totient x := totient_two_mul_odd hodd
    have h2x : 2 * x = x := hx.2 (2 * x) heq
    have hxpos : 0 < x := hx.1
    omega
  · rw [Nat.not_odd_iff_even] at hodd
    rcases hodd with ⟨y, rfl⟩
    by_cases hy : Odd y
    · have heq : Nat.totient y = Nat.totient (y + y) := by
        rw [← two_mul]
        exact (totient_two_mul_odd hy).symm
      have hyx : y = y + y := hx.2 y heq
      have hxpos : 0 < y + y := hx.1
      omega
    · rw [Nat.not_odd_iff_even] at hy
      rcases hy with ⟨z, rfl⟩
      exact ⟨z, by ring⟩

/-- `rad n` is always positive. -/
theorem rad_pos (n : ℕ) : 0 < rad n := by
  unfold rad
  exact Finset.prod_pos fun p hp => (Nat.prime_of_mem_primeFactors hp).pos

/-- Every prime factor of `n` divides `rad n`. -/
theorem dvd_rad_of_mem_primeFactors {n p : ℕ} (hp : p ∈ n.primeFactors) : p ∣ rad n := by
  unfold rad
  exact Finset.dvd_prod_of_mem _ hp

/-- `rad w` divides `w` for every `w : ℕ`. -/
theorem rad_dvd_self (w : ℕ) : rad w ∣ w := by
  unfold rad
  exact Nat.prod_primeFactors_dvd w

/-- Multiplying `z` by `m` whose prime factors all divide `z` multiplies `φ(z)` by `m`. -/
theorem totient_mul_of_primes_dvd :
    ∀ m z : ℕ, (∀ p : ℕ, Nat.Prime p → p ∣ m → p ∣ z) →
      Nat.totient (z * m) = Nat.totient z * m := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro z hprimes
    rcases eq_or_ne m 0 with rfl | hm0
    · simp
    rcases eq_or_ne m 1 with rfl | hm1
    · simp
    have hm_gt : 1 < m := by omega
    let p := m.minFac
    have hp : Nat.Prime p := Nat.minFac_prime hm1
    have hpm : p ∣ m := Nat.minFac_dvd m
    have hpz : p ∣ z := hprimes p hp hpm
    rcases hpm with ⟨m', hm'⟩
    have hm'_lt : m' < m := by
      have hp2 : 2 ≤ p := hp.two_le
      have hm'_pos : 0 < m' := by
        by_contra h
        have : m' = 0 := by omega
        rw [this, mul_zero] at hm'
        exact hm0 hm'
      nlinarith
    have hprimes' : ∀ q : ℕ, Nat.Prime q → q ∣ m' → q ∣ z := by
      intro q hq hqm'
      exact hprimes q hq (hm' ▸ dvd_mul_of_dvd_right hqm' p)
    have hih : Nat.totient (z * m') = Nat.totient z * m' := ih m' hm'_lt z hprimes'
    have hpdvd : p ∣ z * m' := dvd_mul_of_dvd_left hpz m'
    calc
      Nat.totient (z * m) = Nat.totient (p * (z * m')) := by rw [hm']; ring_nf
      _ = p * Nat.totient (z * m') := Nat.totient_mul_of_dvd hpdvd
      _ = p * (Nat.totient z * m') := by rw [hih]
      _ = Nat.totient z * (p * m') := by ring
      _ = Nat.totient z * m := by rw [← hm']

/-- **Step 0**: If `0 < w` and `e ∣ w / rad w`, then `e ∣ w`, every prime divisor of `e`
divides `w`, and `φ(w / e) * e = φ(w)`. -/
theorem totient_div_of_dvd_div_rad {w e : ℕ} (hw : 0 < w) (he : e ∣ w / rad w) :
    e ∣ w ∧ (∀ p : ℕ, Nat.Prime p → p ∣ e → p ∣ w) ∧ Nat.totient (w / e) * e = Nat.totient w := by
  have hrad_dvd : rad w ∣ w := rad_dvd_self w
  have hw_eq : w / rad w * rad w = w := Nat.div_mul_cancel hrad_dvd
  have hq_pos : 0 < w / rad w := Nat.pos_of_ne_zero fun h0 => by
    rw [h0, zero_mul] at hw_eq
    omega
  rcases he with ⟨t, ht⟩
  have he_pos : 0 < e := Nat.pos_of_ne_zero fun h0 => by
    rw [h0, zero_mul] at ht
    omega
  have hw_fac : w = e * (t * rad w) := by
    calc
      w = w / rad w * rad w := hw_eq.symm
      _ = (e * t) * rad w := by rw [ht]
      _ = e * (t * rad w) := by ring
  have hedvd : e ∣ w := ⟨t * rad w, hw_fac⟩
  have hwe_eq : w / e = t * rad w := by
    conv_lhs => rw [hw_fac]
    exact Nat.mul_div_cancel_left (t * rad w) he_pos
  have hprimes_w : ∀ p : ℕ, Nat.Prime p → p ∣ e → p ∣ w := fun p _ hpe => dvd_trans hpe hedvd
  have hprimes_we : ∀ p : ℕ, Nat.Prime p → p ∣ e → p ∣ w / e := by
    intro p hp hpe
    have hpw : p ∣ w := hprimes_w p hp hpe
    have hmem : p ∈ w.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpw, by omega⟩
    have hprad : p ∣ rad w := dvd_rad_of_mem_primeFactors hmem
    rw [hwe_eq]
    exact dvd_mul_of_dvd_right hprad t
  have htot : Nat.totient (w / e) * e = Nat.totient w := by
    have h1 := totient_mul_of_primes_dvd e (w / e) hprimes_we
    rw [Nat.div_mul_cancel hedvd] at h1
    exact h1.symm
  exact ⟨hedvd, hprimes_w, htot⟩

/-- **Step 1 of Ford's Lemma 7.2**: Under the coprime-divisor and `e ∣ (x/d)/rad(x/d)`
hypotheses, if `P = 1 + e * φ(d)` is prime then `P ∣ x`. -/
theorem prime_dvd_of_ford_7_2 {x d e : ℕ}
    (hx : IsCarmichaelCounterexample x)
    (hd : d ∣ x)
    (hcop : Nat.Coprime d (x / d))
    (he : e ∣ (x / d) / rad (x / d))
    (hP : Nat.Prime (1 + e * Nat.totient d)) :
    (1 + e * Nat.totient d) ∣ x := by
  set w := x / d
  set P := 1 + e * Nat.totient d
  have hdw : d * w = x := Nat.mul_div_cancel' hd
  have hw_pos : 0 < w := Nat.pos_of_ne_zero fun h0 => by
    rw [h0, mul_zero] at hdw
    have := hx.1
    omega
  obtain ⟨hedvd, _, htot_w⟩ := totient_div_of_dvd_div_rad hw_pos he
  by_contra hPndvd
  have hwe_dvd_x : w / e ∣ x := dvd_trans (Nat.div_dvd_of_dvd hedvd) (hdw ▸ dvd_mul_left w d)
  have hPndvd_we : ¬ P ∣ w / e := fun h => hPndvd (dvd_trans h hwe_dvd_x)
  have hcopP : Nat.Coprime P (w / e) := hP.coprime_iff_not_dvd.mpr hPndvd_we
  let y := P * (w / e)
  have hy_tot : Nat.totient y = Nat.totient x := by
    calc
      Nat.totient y = Nat.totient P * Nat.totient (w / e) := Nat.totient_mul hcopP
      _ = (P - 1) * Nat.totient (w / e) := by rw [Nat.totient_prime hP]
      _ = (e * Nat.totient d) * Nat.totient (w / e) := by simp [P]
      _ = Nat.totient d * (Nat.totient (w / e) * e) := by ring
      _ = Nat.totient d * Nat.totient w := by rw [htot_w]
      _ = Nat.totient (d * w) := (Nat.totient_mul hcop).symm
      _ = Nat.totient x := by rw [hdw]
  have hyx : y = x := hx.2 y hy_tot
  exact hPndvd (hyx ▸ dvd_mul_right P (w / e))

/-- General Step 2 swap: if `x` is a Carmichael counterexample, `P` is prime, `P ∣ x`, and
every prime dividing `P - 1` divides `x`, then `P ^ 2 ∣ x`. -/
theorem prime_sq_dvd_of_pred_primes_dvd {x P : ℕ}
    (hx : IsCarmichaelCounterexample x)
    (hP : Nat.Prime P)
    (hPdvd : P ∣ x)
    (hpred : ∀ q : ℕ, Nat.Prime q → q ∣ P - 1 → q ∣ x) :
    P ^ 2 ∣ x := by
  by_contra hsq
  set z := x / P
  have hPz : P * z = x := Nat.mul_div_cancel' hPdvd
  have hPndvd_z : ¬ P ∣ z := by
    intro h
    rcases h with ⟨k, hk⟩
    apply hsq
    refine ⟨k, ?_⟩
    calc
      x = P * z := hPz.symm
      _ = P * (P * k) := by rw [hk]
      _ = P ^ 2 * k := by ring
  have hcopPz : Nat.Coprime P z := hP.coprime_iff_not_dvd.mpr hPndvd_z
  have hP2 : 2 ≤ P := hP.two_le
  have hpred_z : ∀ q : ℕ, Nat.Prime q → q ∣ P - 1 → q ∣ z := by
    intro q hq hqPm1
    have hqx : q ∣ P * z := hPz ▸ hpred q hq hqPm1
    rcases hq.dvd_mul.mp hqx with hqP | hqz
    · have hqeq : q = P := (Nat.prime_dvd_prime_iff_eq hq hP).mp hqP
      have hle : q ≤ P - 1 := Nat.le_of_dvd (by omega) hqPm1
      omega
    · exact hqz
  let y := z * (P - 1)
  have hy_tot : Nat.totient y = Nat.totient x := by
    calc
      Nat.totient y = Nat.totient z * (P - 1) := totient_mul_of_primes_dvd (P - 1) z hpred_z
      _ = (P - 1) * Nat.totient z := by ring
      _ = Nat.totient P * Nat.totient z := by rw [Nat.totient_prime hP]
      _ = Nat.totient (P * z) := (Nat.totient_mul hcopPz).symm
      _ = Nat.totient x := by rw [hPz]
  have hyx : y = x := hx.2 y hy_tot
  have hPy : P ∣ z * (P - 1) := by rwa [← hyx] at hPdvd
  rcases hP.dvd_mul.mp hPy with hPz' | hPPm1
  · exact hPndvd_z hPz'
  · have hle : P ≤ P - 1 := Nat.le_of_dvd (by omega) hPPm1
    omega

/-- **Step 2 of Ford's Lemma 7.2**: Given `P = 1 + e * φ(d) ∣ x`, the radical condition
`rad (φ(d)) ∣ x` and `e ∣ (x/d) / rad(x/d)` force `P ^ 2 ∣ x`. -/
theorem prime_sq_dvd_of_ford_7_2 {x d e : ℕ}
    (hx : IsCarmichaelCounterexample x)
    (hd : d ∣ x)
    (hrad : rad (Nat.totient d) ∣ x)
    (he : e ∣ (x / d) / rad (x / d))
    (hP : Nat.Prime (1 + e * Nat.totient d))
    (hPdvd : (1 + e * Nat.totient d) ∣ x) :
    (1 + e * Nat.totient d) ^ 2 ∣ x := by
  set w := x / d
  have hdw : d * w = x := Nat.mul_div_cancel' hd
  have hd_pos : 0 < d := Nat.pos_of_ne_zero fun h0 => by
    rw [h0, zero_mul] at hdw
    have := hx.1
    omega
  have hw_pos : 0 < w := Nat.pos_of_ne_zero fun h0 => by
    rw [h0, mul_zero] at hdw
    have := hx.1
    omega
  obtain ⟨_, hprimes_w, _⟩ := totient_div_of_dvd_div_rad hw_pos he
  apply prime_sq_dvd_of_pred_primes_dvd hx hP hPdvd
  intro q hq hqPm1
  have hqmul : q ∣ e * Nat.totient d := by simpa using hqPm1
  rcases hq.dvd_mul.mp hqmul with hqe | hqd
  · exact dvd_trans (hprimes_w q hq hqe) (hdw ▸ dvd_mul_left w d)
  · have htot_pos : 0 < Nat.totient d := Nat.totient_pos.mpr hd_pos
    have hmem : q ∈ (Nat.totient d).primeFactors :=
      Nat.mem_primeFactors.mpr ⟨hq, hqd, by omega⟩
    exact dvd_trans (dvd_rad_of_mem_primeFactors hmem) hrad

/-- **Ford's Lemma 7.2** (Ford 1998, Ramanujan J. 2; Carmichael 1922 / Klee 1947):
If `x` is a Carmichael counterexample, `d` is a unitary divisor of `x` (`d ∣ x` and
`Nat.Coprime d (x / d)`), `rad (φ(d)) ∣ x`, `e ∣ (x / d) / rad (x / d)`, and
`P = 1 + e * φ(d)` is prime, then `P ^ 2 ∣ x`. -/
theorem ford_lemma_7_2 {x d e : ℕ}
    (hx : IsCarmichaelCounterexample x)
    (hd : d ∣ x)
    (hcop : Nat.Coprime d (x / d))
    (hrad : rad (Nat.totient d) ∣ x)
    (he : e ∣ (x / d) / rad (x / d))
    (hP : Nat.Prime (1 + e * Nat.totient d)) :
    (1 + e * Nat.totient d) ^ 2 ∣ x :=
  prime_sq_dvd_of_ford_7_2 hx hd hrad he hP (prime_dvd_of_ford_7_2 hx hd hcop he hP)

end CarmichaelTotient

end Lemma72

section CaseRules

/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Authors: Tyler B. Hughes
-/
/-!
# First Forced Squares, Case I/II Step Rules, Bit-Sum Soundness, and Certificate Bridge

Formalizes:
1. First forced squares of Carmichael (1922): `9 ∣ x`, `49 ∣ x`, `43^2 ∣ x`, and closure of the
   `d = 1` chain (`1807 = 13 * 139`, only `e ∈ {1, 2, 6, 42}` among divisors of `2 * 3 * 7 * 43`
   give prime `1 + e`).
2. Exact Case I / Case II split (`carmichael_case_split`): either `9 ∣ x ∧ ¬ 27 ∣ x ∧ 13^2 ∣ x`
   (Case I) or `27 ∣ x` (Case II).
3. Case I & Case II certificate step rules matching `ct_bound_check.py` (`CASE_FORMS`):
   `step_6k_plus_1`, `step_case1_12k_plus_1`, `step_case2_18k_plus_1`, plus inductive closures
   `ForcedCase1` / `ForcedCase2`.
4. Square-product divisibility (`base_mul_prod_sq_dvd_case1`, `base_mul_prod_sq_dvd_case2`,
   `base_mul_prod_sq_dvd`) for finite prime sets and pairwise-disjoint chunks.
5. Exact bit-length and base-10 digit lower-bound soundness (`digit_bound_of_bit_sum`,
   `digit_bound_strict_of_bit_sum`, `two_pow_log2_le_self`) matching `ct_bound_check.py`.
6. Multi-witness Lucas primality soundness (`prime_of_lucas_witnesses`, Ford Lemma 7.3) matching
   `ct_bound_check.py`'s per-factor witness check.
7. Parameterized `CarmichaelBoundCertificate` bridge (`carmichael_bound_from_certificate`)
   connecting the unconditional step & bit-sum soundness theorems to external large-scale runs
   such as `ct-bound-3` (explicitly parameterized, never claimed unconditional for `10^100B`).
-/

namespace CarmichaelTotient

/-! ## Divisibility helpers for `w / rad w` -/

/-- If `e * rad w ∣ w`, then `e ∣ w / rad w`. -/
theorem dvd_div_rad_of_mul_rad_dvd {w e : ℕ} (h : e * rad w ∣ w) :
    e ∣ w / rad w := by
  have hrad_pos : 0 < rad w := rad_pos w
  rcases h with ⟨t, ht⟩
  refine ⟨t, ?_⟩
  have h1 : w = (e * t) * rad w := by
    calc
      w = e * rad w * t := ht
      _ = (e * t) * rad w := by ring
  conv_lhs => arg 1; rw [h1]
  rw [Nat.mul_div_cancel _ hrad_pos]

/-- Product of pairwise `Nat.Coprime` divisors of `n` divides `n`. -/
theorem finset_prod_dvd_of_nat_coprime {ι : Type*} [DecidableEq ι]
    {s : Finset ι} {f : ι → ℕ} {n : ℕ}
    (hcop : Set.Pairwise (s : Set ι) fun a b => Nat.Coprime (f a) (f b))
    (hdvd : ∀ a ∈ s, f a ∣ n) :
    (∏ a ∈ s, f a) ∣ n := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have hcop_s : Set.Pairwise (s : Set ι) fun x y => Nat.Coprime (f x) (f y) :=
      hcop.mono (by simp)
    have hdvd_s : (∏ x ∈ s, f x) ∣ n := ih hcop_s fun x hx => hdvd x (Finset.mem_insert_of_mem hx)
    have hcop_a : Nat.Coprime (f a) (∏ x ∈ s, f x) :=
      Nat.Coprime.prod_right fun x hx =>
        hcop (Finset.mem_insert_self a s) (Finset.mem_insert_of_mem hx) (fun h => ha (h ▸ hx))
    exact hcop_a.mul_dvd_of_dvd_of_dvd (hdvd a (Finset.mem_insert_self a s)) hdvd_s

/-- If `0 < w`, `p` is prime, and `p ^ (a + 1) ∣ w`, then `p ^ a ∣ w / rad w`. -/
theorem prime_pow_dvd_div_rad {w p a : ℕ} (hw : 0 < w) (hp : Nat.Prime p)
    (hdvd : p ^ (a + 1) ∣ w) : p ^ a ∣ w / rad w := by
  have hpw : p ∣ w := dvd_trans (dvd_pow_self p (Nat.succ_ne_zero a)) hdvd
  have hmem : p ∈ w.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpw, by omega⟩
  set r := ∏ q ∈ w.primeFactors.erase p, q
  have hrad_eq : rad w = p * r := by
    unfold rad
    exact (Finset.mul_prod_erase w.primeFactors id hmem).symm
  have hr_dvd_w : r ∣ w := by
    have : r ∣ rad w := ⟨p, by rw [hrad_eq, mul_comm]⟩
    exact dvd_trans this (rad_dvd_self w)
  have hcop : Nat.Coprime (p ^ (a + 1)) r := by
    refine Nat.Coprime.pow_left (a + 1) ?_
    refine Nat.Coprime.prod_right fun q hq => ?_
    have hq_mem : q ∈ w.primeFactors := Finset.mem_of_mem_erase hq
    have hq_ne : q ≠ p := Finset.ne_of_mem_erase hq
    have hq_prime : Nat.Prime q := Nat.prime_of_mem_primeFactors hq_mem
    exact (Nat.coprime_primes hp hq_prime).mpr (Ne.symm hq_ne)
  have hmul_dvd : p ^ (a + 1) * r ∣ w := hcop.mul_dvd_of_dvd_of_dvd hdvd hr_dvd_w
  apply dvd_div_rad_of_mul_rad_dvd
  have heq : p ^ a * rad w = p ^ (a + 1) * r := by
    rw [hrad_eq, pow_succ]
    ring
  rw [heq]
  exact hmul_dvd

/-- If `0 < w` and every `p ∈ K` is prime with `p ^ 2 ∣ w`, then `∏ p ∈ K, p ∣ w / rad w`. -/
theorem prod_primes_dvd_div_rad {w : ℕ} {K : Finset ℕ} (hw : 0 < w)
    (hK : ∀ p ∈ K, Nat.Prime p ∧ p ^ 2 ∣ w) :
    (∏ p ∈ K, p) ∣ w / rad w := by
  apply finset_prod_dvd_of_nat_coprime
  · intro p hp q hq hpq
    exact (Nat.coprime_primes (hK p hp).1 (hK q hq).1).mpr hpq
  · intro p hp
    have h1 := prime_pow_dvd_div_rad hw (hK p hp).1 (hK p hp).2
    simpa using h1

/-- Product of primes `≥ 5` is coprime to `2` and `3`. -/
theorem coprime_of_primes_ge_five {K : Finset ℕ} (hK : ∀ p ∈ K, Nat.Prime p ∧ 5 ≤ p) :
    Nat.Coprime 2 (∏ p ∈ K, p) ∧ Nat.Coprime 3 (∏ p ∈ K, p) := by
  constructor
  · refine Nat.Coprime.prod_right fun p hp => ?_
    have ⟨hpr, h5⟩ := hK p hp
    exact (Nat.coprime_primes Nat.prime_two hpr).mpr (by omega)
  · refine Nat.Coprime.prod_right fun p hp => ?_
    have ⟨hpr, h5⟩ := hK p hp
    exact (Nat.coprime_primes Nat.prime_three hpr).mpr (by omega)

/-- Explicit values of `rad` at `1` and `6`. -/
theorem rad_one : rad 1 = 1 := by
  simp [rad]

theorem rad_six : rad 6 = 6 := by
  have h6 : (6 : ℕ) = 2 * 3 := by norm_num
  have hpf : (6 : ℕ).primeFactors = {2, 3} := by
    rw [h6, Nat.primeFactors_mul (by norm_num) (by norm_num),
      Nat.Prime.primeFactors Nat.prime_two, Nat.Prime.primeFactors Nat.prime_three]
    rfl
  simp [rad, hpf]

/-! ## First forced squares (Carmichael 1922) -/

/-- Every Carmichael counterexample is divisible by `9`. -/
theorem nine_dvd_counterexample {x : ℕ} (hx : IsCarmichaelCounterexample x) : 9 ∣ x := by
  have h4 : 2 ^ (1 + 1) ∣ x := by simpa using four_dvd_counterexample hx
  have h2 : 2 ∣ x / rad x := by
    have := prime_pow_dvd_div_rad hx.1 Nat.prime_two h4
    simpa using this
  have hstep := ford_lemma_7_2 (x := x) (d := 1) (e := 2) hx
    (one_dvd x)
    (by simp)
    (by simp [rad_one])
    (by simpa using h2)
    (by norm_num)
  norm_num at hstep
  exact hstep

/-- Every Carmichael counterexample is divisible by `49`. -/
theorem fortynine_dvd_counterexample {x : ℕ} (hx : IsCarmichaelCounterexample x) : 49 ∣ x := by
  have h4 : 2 ^ (1 + 1) ∣ x := by simpa using four_dvd_counterexample hx
  have h9 : 3 ^ (1 + 1) ∣ x := by simpa using nine_dvd_counterexample hx
  have h2 : 2 ∣ x / rad x := by
    have := prime_pow_dvd_div_rad hx.1 Nat.prime_two h4
    simpa using this
  have h3 : 3 ∣ x / rad x := by
    have := prime_pow_dvd_div_rad hx.1 Nat.prime_three h9
    simpa using this
  have h6 : 6 ∣ x / rad x := by
    have hcop : Nat.Coprime 2 3 := by decide
    have := hcop.mul_dvd_of_dvd_of_dvd h2 h3
    norm_num at this
    exact this
  have hstep := ford_lemma_7_2 (x := x) (d := 1) (e := 6) hx
    (one_dvd x)
    (by simp)
    (by simp [rad_one])
    (by simpa using h6)
    (by norm_num)
  norm_num at hstep
  exact hstep

/-- Every Carmichael counterexample is divisible by `43 ^ 2`. -/
theorem fortythree_sq_dvd_counterexample {x : ℕ} (hx : IsCarmichaelCounterexample x) :
    43 ^ 2 ∣ x := by
  have h4 : 2 ^ (1 + 1) ∣ x := by simpa using four_dvd_counterexample hx
  have h9 : 3 ^ (1 + 1) ∣ x := by simpa using nine_dvd_counterexample hx
  have h49 : 7 ^ (1 + 1) ∣ x := by simpa using fortynine_dvd_counterexample hx
  have h2 : 2 ∣ x / rad x := by
    have := prime_pow_dvd_div_rad hx.1 Nat.prime_two h4
    simpa using this
  have h3 : 3 ∣ x / rad x := by
    have := prime_pow_dvd_div_rad hx.1 Nat.prime_three h9
    simpa using this
  have h7 : 7 ∣ x / rad x := by
    have := prime_pow_dvd_div_rad hx.1 (by norm_num : Nat.Prime 7) h49
    simpa using this
  have h6 : 6 ∣ x / rad x := by
    have := (by decide : Nat.Coprime 2 3).mul_dvd_of_dvd_of_dvd h2 h3
    norm_num at this
    exact this
  have h42 : 42 ∣ x / rad x := by
    have := (by decide : Nat.Coprime 6 7).mul_dvd_of_dvd_of_dvd h6 h7
    norm_num at this
    exact this
  have hstep := ford_lemma_7_2 (x := x) (d := 1) (e := 42) hx
    (one_dvd x)
    (by simp)
    (by simp [rad_one])
    (by simpa using h42)
    (by norm_num)
  norm_num at hstep
  exact hstep

/-- Helper for splitting divisors of `p * m` when `p` is prime. -/
private theorem dvd_prime_mul {p m e : ℕ} (hp : Nat.Prime p) (he : e ∣ p * m) :
    e ∣ m ∨ ∃ e', e' ∣ m ∧ e = p * e' := by
  by_cases hpe : p ∣ e
  · rcases hpe with ⟨e', rfl⟩
    right
    exact ⟨e', (mul_dvd_mul_iff_left hp.ne_zero).mp he, rfl⟩
  · left
    exact (hp.coprime_iff_not_dvd.mpr hpe).symm.dvd_of_dvd_mul_left he

/-- Closure of the `d = 1` chain: `1807 = 13 * 139` is composite, and among all 16 divisors `e`
of `2 * 3 * 7 * 43 = 1806`, `1 + e` is prime if and only if `e ∈ {1, 2, 6, 42}`. -/
theorem d_one_chain_closed :
    (¬ Nat.Prime 1807 ∧ 1807 = 13 * 139) ∧
      ∀ e : ℕ, e ∣ 2 * 3 * 7 * 43 → (Nat.Prime (1 + e) ↔ e ∈ ({1, 2, 6, 42} : Finset ℕ)) := by
  have h1807 : ¬ Nat.Prime 1807 ∧ 1807 = 13 * 139 := ⟨by norm_num, by norm_num⟩
  refine ⟨h1807, ?_⟩
  intro e he
  have he' : e ∣ 2 * (3 * (7 * 43)) := by simpa [mul_assoc] using he
  have hcases : e ∈ ({1, 2, 3, 6, 7, 14, 21, 42, 43, 86, 129, 258, 301, 602, 903, 1806} :
      Finset ℕ) := by
    have h43 : ∀ d, d ∣ 43 → d = 1 ∨ d = 43 := fun d hd =>
      (Nat.dvd_prime (by norm_num : Nat.Prime 43)).mp hd
    have h7 : ∀ d, d ∣ 7 * 43 → d = 1 ∨ d = 43 ∨ d = 7 ∨ d = 301 := by
      intro d hd
      rcases dvd_prime_mul (by norm_num : Nat.Prime 7) hd with h | ⟨d', hd', rfl⟩
      · rcases h43 d h with rfl | rfl <;> omega
      · rcases h43 d' hd' with rfl | rfl <;> omega
    have h3 : ∀ d, d ∣ 3 * (7 * 43) →
        d = 1 ∨ d = 43 ∨ d = 7 ∨ d = 301 ∨ d = 3 ∨ d = 129 ∨ d = 21 ∨ d = 903 := by
      intro d hd
      rcases dvd_prime_mul Nat.prime_three hd with h | ⟨d', hd', rfl⟩
      · rcases h7 d h with rfl | rfl | rfl | rfl <;> omega
      · rcases h7 d' hd' with rfl | rfl | rfl | rfl <;> omega
    rcases dvd_prime_mul Nat.prime_two he' with h | ⟨d', hd', rfl⟩
    · rcases h3 e h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    · rcases h3 d' hd' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  simp only [Finset.mem_insert, Finset.mem_singleton] at hcases ⊢
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

/-! ## Case I / Case II step rules -/

/-- **Step rule `6k + 1`** (valid in both Case I and Case II):
For any finite set `K` of primes `≥ 5` whose squares divide `x`, if `6 * (∏ p ∈ K, p) + 1` is
prime then its square divides `x`. -/
theorem step_6k_plus_1 {x : ℕ} {K : Finset ℕ}
    (hx : IsCarmichaelCounterexample x)
    (hK : ∀ p ∈ K, Nat.Prime p ∧ 5 ≤ p ∧ p ^ 2 ∣ x)
    (hP : Nat.Prime (6 * (∏ p ∈ K, p) + 1)) :
    (6 * (∏ p ∈ K, p) + 1) ^ 2 ∣ x := by
  set k := ∏ p ∈ K, p
  have h4 : 2 ^ (1 + 1) ∣ x := by simpa using four_dvd_counterexample hx
  have h9 : 3 ^ (1 + 1) ∣ x := by simpa using nine_dvd_counterexample hx
  have h2 : 2 ∣ x / rad x := by
    have := prime_pow_dvd_div_rad hx.1 Nat.prime_two h4
    simpa using this
  have h3 : 3 ∣ x / rad x := by
    have := prime_pow_dvd_div_rad hx.1 Nat.prime_three h9
    simpa using this
  have h6 : 6 ∣ x / rad x := by
    have := (by decide : Nat.Coprime 2 3).mul_dvd_of_dvd_of_dvd h2 h3
    norm_num at this
    exact this
  have hk : k ∣ x / rad x :=
    prod_primes_dvd_div_rad hx.1 fun p hp => ⟨(hK p hp).1, (hK p hp).2.2⟩
  have ⟨hcop2, hcop3⟩ := coprime_of_primes_ge_five fun p hp => ⟨(hK p hp).1, (hK p hp).2.1⟩
  have hcop6 : Nat.Coprime 6 k := by
    have : (6 : ℕ) = 2 * 3 := by norm_num
    rw [this]
    exact hcop2.mul_left hcop3
  have h6k : 6 * k ∣ x / rad x := hcop6.mul_dvd_of_dvd_of_dvd h6 hk
  have hP' : Nat.Prime (1 + (6 * k) * Nat.totient 1) := by
    simpa [Nat.totient_one, add_comm] using hP
  have hstep := ford_lemma_7_2 (x := x) (d := 1) (e := 6 * k) hx
    (one_dvd x)
    (by simp)
    (by simp [rad_one])
    (by simpa using h6k)
    hP'
  simpa [Nat.totient_one, add_comm] using hstep

/-- **Case I step rule `12k + 1`** (when `¬ 27 ∣ x`, using `d = 9`, `φ(9) = 6`, `e = 2k`):
For any finite set `K` of primes `≥ 5` whose squares divide `x`, if `12 * (∏ p ∈ K, p) + 1` is
prime then its square divides `x`. -/
theorem step_case1_12k_plus_1 {x : ℕ} {K : Finset ℕ}
    (hx : IsCarmichaelCounterexample x)
    (h27 : ¬ 27 ∣ x)
    (hK : ∀ p ∈ K, Nat.Prime p ∧ 5 ≤ p ∧ p ^ 2 ∣ x)
    (hP : Nat.Prime (12 * (∏ p ∈ K, p) + 1)) :
    (12 * (∏ p ∈ K, p) + 1) ^ 2 ∣ x := by
  set k := ∏ p ∈ K, p
  set w := x / 9
  have h9 : 9 ∣ x := nine_dvd_counterexample hx
  have h9w : 9 * w = x := Nat.mul_div_cancel' h9
  have hw_pos : 0 < w := Nat.pos_of_ne_zero fun h0 => by
    rw [h0, mul_zero] at h9w
    have := hx.1
    omega
  have h3ndvd_w : ¬ 3 ∣ w := by
    intro h3w
    rcases h3w with ⟨t, ht⟩
    apply h27
    refine ⟨t, ?_⟩
    calc
      x = 9 * w := h9w.symm
      _ = 9 * (3 * t) := by rw [ht]
      _ = 27 * t := by ring
  have hcop9w : Nat.Coprime 9 w := by
    have hcop3w : Nat.Coprime 3 w := Nat.prime_three.coprime_iff_not_dvd.mpr h3ndvd_w
    have : (9 : ℕ) = 3 ^ 2 := by norm_num
    rw [this]
    exact hcop3w.pow_left 2
  have h4w : 2 ^ (1 + 1) ∣ w := by
    have h4x : 4 ∣ 9 * w := h9w.symm ▸ four_dvd_counterexample hx
    have hcop49 : Nat.Coprime 4 9 := by decide
    have := hcop49.dvd_of_dvd_mul_left h4x
    simpa using this
  have h2w : 2 ∣ w / rad w := by
    have := prime_pow_dvd_div_rad hw_pos Nat.prime_two h4w
    simpa using this
  have hKw : ∀ p ∈ K, Nat.Prime p ∧ p ^ 2 ∣ w := by
    intro p hp
    have ⟨hpr, h5, hp2x⟩ := hK p hp
    have hcop_p9 : Nat.Coprime (p ^ 2) 9 := by
      have hcop_p3 : Nat.Coprime p 3 := (Nat.coprime_primes hpr Nat.prime_three).mpr (by omega)
      have : (9 : ℕ) = 3 ^ 2 := by norm_num
      rw [this]
      exact (hcop_p3.pow_left 2).pow_right 2
    exact ⟨hpr, hcop_p9.dvd_of_dvd_mul_left (h9w.symm ▸ hp2x)⟩
  have hkw : k ∣ w / rad w := prod_primes_dvd_div_rad hw_pos hKw
  have ⟨hcop2, _⟩ := coprime_of_primes_ge_five fun p hp => ⟨(hK p hp).1, (hK p hp).2.1⟩
  have h2k : 2 * k ∣ w / rad w := hcop2.mul_dvd_of_dvd_of_dvd h2w hkw
  have htot9 : Nat.totient 9 = 6 := by decide
  have hrad9 : rad (Nat.totient 9) ∣ x := by
    rw [htot9, rad_six]
    have h2x : 2 ∣ x := dvd_trans (by norm_num : 2 ∣ 4) (four_dvd_counterexample hx)
    have h3x : 3 ∣ x := dvd_trans (by norm_num : 3 ∣ 9) h9
    have := (by decide : Nat.Coprime 2 3).mul_dvd_of_dvd_of_dvd h2x h3x
    norm_num at this
    exact this
  have hPeq : 1 + (2 * k) * Nat.totient 9 = 12 * k + 1 := by
    rw [htot9]
    ring
  have hstep := ford_lemma_7_2 (x := x) (d := 9) (e := 2 * k) hx h9 hcop9w hrad9 h2k (hPeq.symm ▸ hP)
  rwa [hPeq] at hstep

/-- **Case II step rule `18k + 1`** (when `27 ∣ x`, using `d = 1`, `e = 18k`):
For any finite set `K` of primes `≥ 5` whose squares divide `x`, if `18 * (∏ p ∈ K, p) + 1` is
prime then its square divides `x`. -/
theorem step_case2_18k_plus_1 {x : ℕ} {K : Finset ℕ}
    (hx : IsCarmichaelCounterexample x)
    (h27 : 27 ∣ x)
    (hK : ∀ p ∈ K, Nat.Prime p ∧ 5 ≤ p ∧ p ^ 2 ∣ x)
    (hP : Nat.Prime (18 * (∏ p ∈ K, p) + 1)) :
    (18 * (∏ p ∈ K, p) + 1) ^ 2 ∣ x := by
  set k := ∏ p ∈ K, p
  have h4 : 2 ^ (1 + 1) ∣ x := by simpa using four_dvd_counterexample hx
  have h2 : 2 ∣ x / rad x := by
    have := prime_pow_dvd_div_rad hx.1 Nat.prime_two h4
    simpa using this
  have h9 : 9 ∣ x / rad x := by
    have h33 : 3 ^ (2 + 1) ∣ x := by simpa using h27
    have := prime_pow_dvd_div_rad hx.1 Nat.prime_three h33
    simpa using this
  have h18 : 18 ∣ x / rad x := by
    have := (by decide : Nat.Coprime 2 9).mul_dvd_of_dvd_of_dvd h2 h9
    norm_num at this
    exact this
  have hk : k ∣ x / rad x :=
    prod_primes_dvd_div_rad hx.1 fun p hp => ⟨(hK p hp).1, (hK p hp).2.2⟩
  have ⟨hcop2, hcop3⟩ := coprime_of_primes_ge_five fun p hp => ⟨(hK p hp).1, (hK p hp).2.1⟩
  have hcop18 : Nat.Coprime 18 k := by
    have : (18 : ℕ) = 2 * 3 ^ 2 := by norm_num
    rw [this]
    exact hcop2.mul_left (hcop3.pow_left 2)
  have h18k : 18 * k ∣ x / rad x := hcop18.mul_dvd_of_dvd_of_dvd h18 hk
  have hP' : Nat.Prime (1 + (18 * k) * Nat.totient 1) := by
    simpa [Nat.totient_one, add_comm] using hP
  have hstep := ford_lemma_7_2 (x := x) (d := 1) (e := 18 * k) hx
    (one_dvd x)
    (by simp)
    (by simp [rad_one])
    (by simpa using h18k)
    hP'
  simpa [Nat.totient_one, add_comm] using hstep

/-- In Case I (`¬ 27 ∣ x`), `13 ^ 2 ∣ x`. -/
theorem thirteen_sq_dvd_case1 {x : ℕ} (hx : IsCarmichaelCounterexample x) (h27 : ¬ 27 ∣ x) :
    13 ^ 2 ∣ x := by
  have hstep := step_case1_12k_plus_1 (x := x) (K := ∅) hx h27 (by simp) (by norm_num)
  simpa using hstep

/-- **Exact Case I / Case II split** (Carmichael 1922; Ford 1998 §7.3):
Every Carmichael counterexample satisfies either `(9 ∣ x ∧ ¬ 27 ∣ x ∧ 13 ^ 2 ∣ x)` (Case I)
or `27 ∣ x` (Case II). -/
theorem carmichael_case_split {x : ℕ} (hx : IsCarmichaelCounterexample x) :
    (9 ∣ x ∧ ¬ 27 ∣ x ∧ 13 ^ 2 ∣ x) ∨ 27 ∣ x := by
  by_cases h27 : 27 ∣ x
  · exact Or.inr h27
  · exact Or.inl ⟨nine_dvd_counterexample hx, h27, thirteen_sq_dvd_case1 hx h27⟩

/-! ## Inductive closure of Case I and Case II step rules -/

/-- Primes `p ≥ 5` derivable in Case I (`¬ 27 ∣ x`) by repeated application of the
`6k + 1` and `12k + 1` rules (starting from `K = ∅`, which gives `7` and `13`). -/
inductive ForcedCase1 : ℕ → Prop
  | step6 {K : Finset ℕ} :
      (∀ q ∈ K, ForcedCase1 q) →
      Nat.Prime (6 * (∏ q ∈ K, q) + 1) →
      ForcedCase1 (6 * (∏ q ∈ K, q) + 1)
  | step12 {K : Finset ℕ} :
      (∀ q ∈ K, ForcedCase1 q) →
      Nat.Prime (12 * (∏ q ∈ K, q) + 1) →
      ForcedCase1 (12 * (∏ q ∈ K, q) + 1)

/-- Primes `p ≥ 5` derivable in Case II (`27 ∣ x`) by repeated application of the
`6k + 1` and `18k + 1` rules (starting from `K = ∅`, which gives `7` and `19`). -/
inductive ForcedCase2 : ℕ → Prop
  | step6 {K : Finset ℕ} :
      (∀ q ∈ K, ForcedCase2 q) →
      Nat.Prime (6 * (∏ q ∈ K, q) + 1) →
      ForcedCase2 (6 * (∏ q ∈ K, q) + 1)
  | step18 {K : Finset ℕ} :
      (∀ q ∈ K, ForcedCase2 q) →
      Nat.Prime (18 * (∏ q ∈ K, q) + 1) →
      ForcedCase2 (18 * (∏ q ∈ K, q) + 1)

/-- Every prime in `ForcedCase1` is prime, `≥ 5`, and its square divides any Case I
counterexample. -/
theorem forcedCase1_sound {x p : ℕ} (hx : IsCarmichaelCounterexample x) (h27 : ¬ 27 ∣ x)
    (hp : ForcedCase1 p) : Nat.Prime p ∧ 5 ≤ p ∧ p ^ 2 ∣ x := by
  induction hp with
  | step6 _ hprime ih =>
    have hk_pos : 1 ≤ ∏ q ∈ _, q := Finset.one_le_prod fun q hq => by
      have := (ih q hq).2.1
      omega
    exact ⟨hprime, by omega, step_6k_plus_1 hx ih hprime⟩
  | step12 _ hprime ih =>
    have hk_pos : 1 ≤ ∏ q ∈ _, q := Finset.one_le_prod fun q hq => by
      have := (ih q hq).2.1
      omega
    exact ⟨hprime, by omega, step_case1_12k_plus_1 hx h27 ih hprime⟩

/-- Every prime in `ForcedCase2` is prime, `≥ 5`, and its square divides any Case II
counterexample. -/
theorem forcedCase2_sound {x p : ℕ} (hx : IsCarmichaelCounterexample x) (h27 : 27 ∣ x)
    (hp : ForcedCase2 p) : Nat.Prime p ∧ 5 ≤ p ∧ p ^ 2 ∣ x := by
  induction hp with
  | step6 _ hprime ih =>
    have hk_pos : 1 ≤ ∏ q ∈ _, q := Finset.one_le_prod fun q hq => by
      have := (ih q hq).2.1
      omega
    exact ⟨hprime, by omega, step_6k_plus_1 hx ih hprime⟩
  | step18 _ hprime ih =>
    have hk_pos : 1 ≤ ∏ q ∈ _, q := Finset.one_le_prod fun q hq => by
      have := (ih q hq).2.1
      omega
    exact ⟨hprime, by omega, step_case2_18k_plus_1 hx h27 ih hprime⟩

/-! ## Square-product divisibility -/

/-- For any finite set `S` of primes `≥ 5` whose squares divide `x`, the product
`(4 * 9) * ∏ p ∈ S, p ^ 2` divides `x`. -/
theorem base_mul_prod_sq_dvd_case1 {x : ℕ} (hx : IsCarmichaelCounterexample x)
    (S : Finset ℕ) (hS : ∀ p ∈ S, Nat.Prime p ∧ 5 ≤ p ∧ p ^ 2 ∣ x) :
    (4 * 9) * (∏ p ∈ S, p ^ 2) ∣ x := by
  have hbase : 4 * 9 ∣ x :=
    (by decide : Nat.Coprime 4 9).mul_dvd_of_dvd_of_dvd
      (four_dvd_counterexample hx) (nine_dvd_counterexample hx)
  have hprod : (∏ p ∈ S, p ^ 2) ∣ x := by
    apply finset_prod_dvd_of_nat_coprime
    · intro p hp q hq hpq
      exact ((Nat.coprime_primes (hS p hp).1 (hS q hq).1).mpr hpq).pow 2 2
    · intro p hp
      exact (hS p hp).2.2
  have hcop : Nat.Coprime (4 * 9) (∏ p ∈ S, p ^ 2) := by
    have ⟨hcop2, hcop3⟩ := coprime_of_primes_ge_five fun p hp => ⟨(hS p hp).1, (hS p hp).2.1⟩
    have hsq : (∏ p ∈ S, p ^ 2) = (∏ p ∈ S, p) ^ 2 := Finset.prod_pow S 2 (fun p => p)
    rw [hsq]
    have h4 : Nat.Coprime 4 (∏ p ∈ S, p) := by
      have : (4 : ℕ) = 2 ^ 2 := by norm_num
      rw [this]
      exact hcop2.pow_left 2
    have h9 : Nat.Coprime 9 (∏ p ∈ S, p) := by
      have : (9 : ℕ) = 3 ^ 2 := by norm_num
      rw [this]
      exact hcop3.pow_left 2
    exact (h4.mul_left h9).pow_right 2
  exact hcop.mul_dvd_of_dvd_of_dvd hbase hprod

/-- For any finite set `S` of primes `≥ 5` whose squares divide a Case II counterexample
(`27 ∣ x`), the product `(4 * 27) * ∏ p ∈ S, p ^ 2` divides `x`. -/
theorem base_mul_prod_sq_dvd_case2 {x : ℕ} (hx : IsCarmichaelCounterexample x) (h27 : 27 ∣ x)
    (S : Finset ℕ) (hS : ∀ p ∈ S, Nat.Prime p ∧ 5 ≤ p ∧ p ^ 2 ∣ x) :
    (4 * 27) * (∏ p ∈ S, p ^ 2) ∣ x := by
  have hbase : 4 * 27 ∣ x :=
    (by decide : Nat.Coprime 4 27).mul_dvd_of_dvd_of_dvd (four_dvd_counterexample hx) h27
  have hprod : (∏ p ∈ S, p ^ 2) ∣ x := by
    apply finset_prod_dvd_of_nat_coprime
    · intro p hp q hq hpq
      exact ((Nat.coprime_primes (hS p hp).1 (hS q hq).1).mpr hpq).pow 2 2
    · intro p hp
      exact (hS p hp).2.2
  have hcop : Nat.Coprime (4 * 27) (∏ p ∈ S, p ^ 2) := by
    have ⟨hcop2, hcop3⟩ := coprime_of_primes_ge_five fun p hp => ⟨(hS p hp).1, (hS p hp).2.1⟩
    have hsq : (∏ p ∈ S, p ^ 2) = (∏ p ∈ S, p) ^ 2 := Finset.prod_pow S 2 (fun p => p)
    rw [hsq]
    have h4 : Nat.Coprime 4 (∏ p ∈ S, p) := by
      have : (4 : ℕ) = 2 ^ 2 := by norm_num
      rw [this]
      exact hcop2.pow_left 2
    have h27c : Nat.Coprime 27 (∏ p ∈ S, p) := by
      have : (27 : ℕ) = 3 ^ 3 := by norm_num
      rw [this]
      exact hcop3.pow_left 3
    exact (h4.mul_left h27c).pow_right 2
  exact hcop.mul_dvd_of_dvd_of_dvd hbase hprod

/-- Unified square-product divisibility statement covering both Case I (`4 * 9`) and Case II
(`4 * 27`). -/
theorem base_mul_prod_sq_dvd {x : ℕ} (hx : IsCarmichaelCounterexample x)
    (S : Finset ℕ) (hS : ∀ p ∈ S, Nat.Prime p ∧ 5 ≤ p ∧ p ^ 2 ∣ x) :
    (4 * 9) * (∏ p ∈ S, p ^ 2) ∣ x ∧ (27 ∣ x → (4 * 27) * (∏ p ∈ S, p ^ 2) ∣ x) :=
  ⟨base_mul_prod_sq_dvd_case1 hx S hS, fun h27 => base_mul_prod_sq_dvd_case2 hx h27 S hS⟩

/-- Chunked product identity: for pairwise-disjoint prime chunks `chunkPrimes c`,
`∏ c ∈ chunks, (∏ p ∈ chunkPrimes c, p) ^ 2 = ∏ p ∈ chunks.biUnion chunkPrimes, p ^ 2`. -/
theorem prod_chunk_sq_eq_biUnion {ι : Type*} [DecidableEq ι]
    (chunks : Finset ι) (chunkPrimes : ι → Finset ℕ)
    (hdisj : Set.PairwiseDisjoint (chunks : Set ι) chunkPrimes) :
    (∏ c ∈ chunks, (∏ p ∈ chunkPrimes c, p) ^ 2) =
      ∏ p ∈ chunks.biUnion chunkPrimes, p ^ 2 := by
  rw [Finset.prod_biUnion hdisj]
  refine Finset.prod_congr rfl fun c _ => ?_
  rw [Finset.prod_pow]

/-! ## Bit-length & base-10 digit lower-bound soundness (`ct_bound_check.py`) -/

/-- Exact link to Python's `n.bit_length() - 1`: for `n > 0`, `2 ^ n.log2 ≤ n`. -/
theorem two_pow_log2_le_self {n : ℕ} (hn : 0 < n) : 2 ^ n.log2 ≤ n := by
  rw [Nat.log2_eq_log_two]
  exact Nat.pow_log_le_self 2 (by omega)

/-- Helper: `∏ c ∈ s, a ^ f c = a ^ ∑ c ∈ s, f c`. -/
private theorem prod_pow_eq_pow_sum_nat {ι : Type*} (s : Finset ι) (a : ℕ) (f : ι → ℕ) :
    (∏ c ∈ s, a ^ f c) = a ^ (∑ c ∈ s, f c) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert c s hc ih =>
    rw [Finset.prod_insert hc, Finset.sum_insert hc, pow_add, ih]

/-- **Bit-sum to base-10 digit bound soundness** (exact match to `ct_bound_check.py`'s `bits_of`
and `log10_2_below`):
If `B * ∏ c ∈ chunks, (G c) ^ 2 ∣ x` (`0 < x`), `2 ^ b0 ≤ B`, `∀ c ∈ chunks, 2 ^ (bc c) ≤ (G c)^2`,
`0 < q10`, and `10 ^ p10 < 2 ^ q10`, then `10 ^ (p10 * (b0 + ∑ c ∈ chunks, bc c) / q10) ≤ x`. -/
theorem digit_bound_of_bit_sum {ι : Type*}
    {x B b0 p10 q10 : ℕ} {chunks : Finset ι} {G bc : ι → ℕ}
    (hx : 0 < x)
    (hdvd : B * (∏ c ∈ chunks, (G c) ^ 2) ∣ x)
    (hb0 : 2 ^ b0 ≤ B)
    (hbc : ∀ c ∈ chunks, 2 ^ (bc c) ≤ (G c) ^ 2)
    (hq10 : 0 < q10)
    (hlog : 10 ^ p10 < 2 ^ q10) :
    10 ^ (p10 * (b0 + ∑ c ∈ chunks, bc c) / q10) ≤ x := by
  have _ := hq10
  set bits := b0 + ∑ c ∈ chunks, bc c
  set D := p10 * bits / q10
  have hprod_le : 2 ^ (∑ c ∈ chunks, bc c) ≤ ∏ c ∈ chunks, (G c) ^ 2 := by
    rw [← prod_pow_eq_pow_sum_nat chunks 2 bc]
    exact Finset.prod_le_prod fun c hc => hbc c hc
  have hbits_le_x : 2 ^ bits ≤ x := by
    calc
      2 ^ bits = 2 ^ b0 * 2 ^ (∑ c ∈ chunks, bc c) := pow_add 2 b0 _
      _ ≤ B * (∏ c ∈ chunks, (G c) ^ 2) := Nat.mul_le_mul hb0 hprod_le
      _ ≤ x := Nat.le_of_dvd hx hdvd
  rcases Nat.eq_zero_or_pos p10 with rfl | hp10
  · simp [D]
    omega
  have hDq : D * q10 ≤ p10 * bits := Nat.div_mul_le_self (p10 * bits) q10
  have hpow_le : (10 ^ D) ^ p10 ≤ x ^ p10 := by
    calc
      (10 ^ D) ^ p10 = (10 ^ p10) ^ D := by rw [← pow_mul, ← pow_mul, mul_comm]
      _ ≤ (2 ^ q10) ^ D := Nat.pow_le_pow_left (le_of_lt hlog) D
      _ = 2 ^ (D * q10) := by rw [← pow_mul, mul_comm]
      _ ≤ 2 ^ (p10 * bits) := Nat.pow_le_pow_right (by norm_num) hDq
      _ = (2 ^ bits) ^ p10 := by rw [← pow_mul, mul_comm]
      _ ≤ x ^ p10 := Nat.pow_le_pow_left hbits_le_x p10
  exact (Nat.pow_le_pow_iff_left (by omega : p10 ≠ 0)).mp hpow_le

/-- Strict version of `digit_bound_of_bit_sum`: whenever the resulting digit count `D` is
positive, `10 ^ D < x`. -/
theorem digit_bound_strict_of_bit_sum {ι : Type*}
    {x B b0 p10 q10 : ℕ} {chunks : Finset ι} {G bc : ι → ℕ}
    (hx : 0 < x)
    (hdvd : B * (∏ c ∈ chunks, (G c) ^ 2) ∣ x)
    (hb0 : 2 ^ b0 ≤ B)
    (hbc : ∀ c ∈ chunks, 2 ^ (bc c) ≤ (G c) ^ 2)
    (hq10 : 0 < q10)
    (hlog : 10 ^ p10 < 2 ^ q10)
    (hDpos : 0 < p10 * (b0 + ∑ c ∈ chunks, bc c) / q10) :
    10 ^ (p10 * (b0 + ∑ c ∈ chunks, bc c) / q10) < x := by
  have _ := hq10
  set bits := b0 + ∑ c ∈ chunks, bc c
  set D := p10 * bits / q10
  have hp10 : 0 < p10 := by
    by_contra h
    have h0 : p10 = 0 := by omega
    simp [D, h0] at hDpos
  have hprod_le : 2 ^ (∑ c ∈ chunks, bc c) ≤ ∏ c ∈ chunks, (G c) ^ 2 := by
    rw [← prod_pow_eq_pow_sum_nat chunks 2 bc]
    exact Finset.prod_le_prod fun c hc => hbc c hc
  have hbits_le_x : 2 ^ bits ≤ x := by
    calc
      2 ^ bits = 2 ^ b0 * 2 ^ (∑ c ∈ chunks, bc c) := pow_add 2 b0 _
      _ ≤ B * (∏ c ∈ chunks, (G c) ^ 2) := Nat.mul_le_mul hb0 hprod_le
      _ ≤ x := Nat.le_of_dvd hx hdvd
  have hDq : D * q10 ≤ p10 * bits := Nat.div_mul_le_self (p10 * bits) q10
  have hpow_lt : (10 ^ D) ^ p10 < x ^ p10 := by
    calc
      (10 ^ D) ^ p10 = (10 ^ p10) ^ D := by rw [← pow_mul, ← pow_mul, mul_comm]
      _ < (2 ^ q10) ^ D := Nat.pow_lt_pow_left hlog (by omega : D ≠ 0)
      _ = 2 ^ (D * q10) := by rw [← pow_mul, mul_comm]
      _ ≤ 2 ^ (p10 * bits) := Nat.pow_le_pow_right (by norm_num) hDq
      _ = (2 ^ bits) ^ p10 := by rw [← pow_mul, mul_comm]
      _ ≤ x ^ p10 := Nat.pow_le_pow_left hbits_le_x p10
  exact (Nat.pow_lt_pow_iff_left (by omega : p10 ≠ 0)).mp hpow_lt

/-! ## Multi-witness Lucas primality test (Ford Lemma 7.3 / `ct_bound_check.py`) -/

/-- **Ford Lemma 7.3 / Multi-witness Lucas primality test** (the exact primality check used in
`ct_bound_check.py`): if `p ≥ 2` and for every prime divisor `q` of `p - 1` there exists a
witness `a` with `a ^ (p - 1) % p = 1` and `a ^ ((p - 1) / q) % p ≠ 1`, then `p` is prime. -/
theorem prime_of_lucas_witnesses {p : ℕ} (hp : 2 ≤ p)
    (hw : ∀ q : ℕ, Nat.Prime q → q ∣ p - 1 →
      ∃ a : ℕ, a ^ (p - 1) % p = 1 ∧ a ^ ((p - 1) / q) % p ≠ 1) :
    Nat.Prime p := by
  have : NeZero p := ⟨by omega⟩
  have hpm1_pos : 0 < p - 1 := by omega
  have htot_pos : 0 < Nat.totient p := Nat.totient_pos.mpr (by omega)
  have htot_le : Nat.totient p ≤ p - 1 := by
    have := Nat.totient_lt p (by omega)
    omega
  have hdvd : p - 1 ∣ Nat.totient p := by
    rw [← Nat.factorization_le_iff_dvd (by omega) (by omega)]
    intro q
    by_cases hq : Nat.Prime q ∧ q ∣ p - 1
    · rcases hq with ⟨hq_prime, hq_dvd⟩
      obtain ⟨a, ha1, haq⟩ := hw q hq_prime hq_dvd
      have hcast1 : ((a : ZMod p) ^ (p - 1)) = 1 := by
        rw [← Nat.cast_pow]
        conv_rhs => rw [← Nat.cast_one]
        rw [ZMod.natCast_eq_natCast_iff]
        change a ^ (p - 1) % p = 1 % p
        rw [ha1, Nat.mod_eq_of_lt (by omega)]
      have hcastq : ((a : ZMod p) ^ ((p - 1) / q)) ≠ 1 := by
        intro h
        rw [← Nat.cast_pow] at h
        have h' : ((a ^ ((p - 1) / q) : ℕ) : ZMod p) = ((1 : ℕ) : ZMod p) := by
          simpa using h
        rw [ZMod.natCast_eq_natCast_iff] at h'
        change a ^ ((p - 1) / q) % p = 1 % p at h'
        have h1m : 1 % p = 1 := Nat.mod_eq_of_lt (by omega)
        rw [h1m] at h'
        exact haq h'
      have hunit : IsUnit (a : ZMod p) := by
        rw [isUnit_iff_exists_inv]
        refine ⟨(a : ZMod p) ^ (p - 2), ?_⟩
        rw [← pow_succ']
        have : p - 2 + 1 = p - 1 := by omega
        rw [this, hcast1]
      rcases hunit with ⟨u, hu⟩
      have hu1 : u ^ (p - 1) = 1 := by
        apply Units.ext
        simpa [hu] using hcast1
      have huq : u ^ ((p - 1) / q) ≠ 1 := by
        intro h
        apply hcastq
        simpa [hu] using congrArg Units.val h
      set d := orderOf u
      have hd_dvd_pm1 : d ∣ p - 1 := orderOf_dvd_of_pow_eq_one hu1
      have hd_ndvd_div : ¬ d ∣ (p - 1) / q := fun h => huq (orderOf_dvd_iff_pow_eq_one.mp h)
      have hd_dvd_tot : d ∣ Nat.totient p := by
        have hcard : Fintype.card (ZMod p)ˣ = Nat.totient p := ZMod.card_units_eq_totient p
        rw [← hcard]
        exact orderOf_dvd_card
      have hd_pos : 0 < d := orderOf_pos u
      have hle_d : (p - 1).factorization q ≤ d.factorization q := by
        by_contra hlt
        have hlt' : d.factorization q < (p - 1).factorization q := Nat.lt_of_not_ge hlt
        have hqd : q * d ∣ p - 1 := by
          rw [← Nat.factorization_le_iff_dvd (mul_ne_zero hq_prime.ne_zero (by omega)) (by omega)]
          intro r
          rw [Nat.factorization_mul hq_prime.ne_zero (by omega)]
          simp only [Finsupp.add_apply]
          by_cases hr : r = q
          · subst hr
            rw [hq_prime.factorization_self]
            omega
          · have hq0 : q.factorization r = 0 := by
              rw [hq_prime.factorization]
              exact Finsupp.single_eq_of_ne hr
            rw [hq0, zero_add]
            exact (Nat.factorization_le_iff_dvd (by omega) (by omega)).mpr hd_dvd_pm1 r
        apply hd_ndvd_div
        rcases hqd with ⟨t, ht⟩
        refine ⟨t, ?_⟩
        have h1 : p - 1 = (d * t) * q := by
          calc
            p - 1 = q * d * t := ht
            _ = (d * t) * q := by ring
        rw [h1, Nat.mul_div_cancel _ hq_prime.pos]
      have hd_le_tot : d.factorization q ≤ (Nat.totient p).factorization q :=
        (Nat.factorization_le_iff_dvd (by omega) (by omega)).mpr hd_dvd_tot q
      exact le_trans hle_d hd_le_tot
    · have h0 : (p - 1).factorization q = 0 := by
        by_cases hqp : Nat.Prime q
        · have hnd : ¬ q ∣ p - 1 := fun hd => hq ⟨hqp, hd⟩
          exact Nat.factorization_eq_zero_of_not_dvd hnd
        · exact Nat.factorization_eq_zero_of_not_prime (p - 1) hqp
      rw [h0]
      exact Nat.zero_le _
  have htot_eq : Nat.totient p = p - 1 := le_antisymm htot_le (Nat.le_of_dvd htot_pos hdvd)
  exact (Nat.totient_eq_iff_prime (by omega)).mp htot_eq

/-! ## Conditional `ct-bound-3` Certificate Bridge -/

/-- A verified Case I certificate witnessing pairwise-disjoint chunks of Case I forced primes
(`ForcedCase1`), bit-length lower bounds on base `4 * 9` and each chunk square product, and an
exact rational lower bound `p10 / q10 < log10(2)` (`10 ^ p10 < 2 ^ q10`). -/
structure Case1Certificate where
  ι : Type
  [decEq : DecidableEq ι]
  chunks : Finset ι
  chunkPrimes : ι → Finset ℕ
  pairwiseDisjoint : Set.PairwiseDisjoint (chunks : Set ι) chunkPrimes
  allForced : ∀ c ∈ chunks, ∀ p ∈ chunkPrimes c, ForcedCase1 p
  b0 : ℕ
  hb0 : 2 ^ b0 ≤ 4 * 9
  bc : ι → ℕ
  hbc : ∀ c ∈ chunks, 2 ^ (bc c) ≤ (∏ p ∈ chunkPrimes c, p) ^ 2
  p10 : ℕ
  q10 : ℕ
  hq10 : 0 < q10
  hlog : 10 ^ p10 < 2 ^ q10

attribute [instance] Case1Certificate.decEq

/-- Base-10 digit lower bound certified by a `Case1Certificate`. -/
def Case1Certificate.digits (cert : Case1Certificate) : ℕ :=
  cert.p10 * (cert.b0 + ∑ c ∈ cert.chunks, cert.bc c) / cert.q10

/-- A verified Case II certificate witnessing pairwise-disjoint chunks of Case II forced primes
(`ForcedCase2`), bit-length lower bounds on base `4 * 27` and each chunk square product, and an
exact rational lower bound `p10 / q10 < log10(2)` (`10 ^ p10 < 2 ^ q10`). -/
structure Case2Certificate where
  ι : Type
  [decEq : DecidableEq ι]
  chunks : Finset ι
  chunkPrimes : ι → Finset ℕ
  pairwiseDisjoint : Set.PairwiseDisjoint (chunks : Set ι) chunkPrimes
  allForced : ∀ c ∈ chunks, ∀ p ∈ chunkPrimes c, ForcedCase2 p
  b0 : ℕ
  hb0 : 2 ^ b0 ≤ 4 * 27
  bc : ι → ℕ
  hbc : ∀ c ∈ chunks, 2 ^ (bc c) ≤ (∏ p ∈ chunkPrimes c, p) ^ 2
  p10 : ℕ
  q10 : ℕ
  hq10 : 0 < q10
  hlog : 10 ^ p10 < 2 ^ q10

attribute [instance] Case2Certificate.decEq

/-- Base-10 digit lower bound certified by a `Case2Certificate`. -/
def Case2Certificate.digits (cert : Case2Certificate) : ℕ :=
  cert.p10 * (cert.b0 + ∑ c ∈ cert.chunks, cert.bc c) / cert.q10

/-- Paired Case I + Case II certificate interface matching the external `ct-bound-3`
1.965B-prime verification pipeline (`ct_bound_check.py`). This structure is an explicit
parameterized bridge: the `ct-bound-3` bound `10^100,000,160,994` is NOT proved unconditionally
in the Lean kernel; rather, `carmichael_bound_from_certificate` proves that ANY valid pair of
Case I and Case II certificates unconditionally forces `10 ^ min(D₁, D₂) ≤ x`. -/
structure CarmichaelBoundCertificate where
  case1 : Case1Certificate
  case2 : Case2Certificate

/-- Overall digit lower bound `min(D₁, D₂)` certified by a `CarmichaelBoundCertificate`. -/
def CarmichaelBoundCertificate.digits (cert : CarmichaelBoundCertificate) : ℕ :=
  min cert.case1.digits cert.case2.digits

/-- Soundness of a `Case1Certificate` on any Case I counterexample (`¬ 27 ∣ x`). -/
theorem case1_bound_from_certificate (cert : Case1Certificate) {x : ℕ}
    (hx : IsCarmichaelCounterexample x) (h27 : ¬ 27 ∣ x) :
    10 ^ cert.digits ≤ x := by
  have hS : ∀ p ∈ cert.chunks.biUnion cert.chunkPrimes, Nat.Prime p ∧ 5 ≤ p ∧ p ^ 2 ∣ x := by
    intro p hp
    rcases Finset.mem_biUnion.mp hp with ⟨c, hc, hpc⟩
    exact forcedCase1_sound hx h27 (cert.allForced c hc p hpc)
  have hdvd : (4 * 9) * (∏ c ∈ cert.chunks, (∏ p ∈ cert.chunkPrimes c, p) ^ 2) ∣ x := by
    rw [prod_chunk_sq_eq_biUnion cert.chunks cert.chunkPrimes cert.pairwiseDisjoint]
    exact base_mul_prod_sq_dvd_case1 hx _ hS
  exact digit_bound_of_bit_sum hx.1 hdvd cert.hb0 cert.hbc cert.hq10 cert.hlog

/-- Soundness of a `Case2Certificate` on any Case II counterexample (`27 ∣ x`). -/
theorem case2_bound_from_certificate (cert : Case2Certificate) {x : ℕ}
    (hx : IsCarmichaelCounterexample x) (h27 : 27 ∣ x) :
    10 ^ cert.digits ≤ x := by
  have hS : ∀ p ∈ cert.chunks.biUnion cert.chunkPrimes, Nat.Prime p ∧ 5 ≤ p ∧ p ^ 2 ∣ x := by
    intro p hp
    rcases Finset.mem_biUnion.mp hp with ⟨c, hc, hpc⟩
    exact forcedCase2_sound hx h27 (cert.allForced c hc p hpc)
  have hdvd : (4 * 27) * (∏ c ∈ cert.chunks, (∏ p ∈ cert.chunkPrimes c, p) ^ 2) ∣ x := by
    rw [prod_chunk_sq_eq_biUnion cert.chunks cert.chunkPrimes cert.pairwiseDisjoint]
    exact base_mul_prod_sq_dvd_case2 hx h27 _ hS
  exact digit_bound_of_bit_sum hx.1 hdvd cert.hb0 cert.hbc cert.hq10 cert.hlog

/-- **Conditional `ct-bound-3` certificate bridge**:
For any valid `CarmichaelBoundCertificate`, every Carmichael totient counterexample satisfies
`10 ^ cert.digits ≤ x`. -/
theorem carmichael_bound_from_certificate (cert : CarmichaelBoundCertificate) {x : ℕ}
    (hx : IsCarmichaelCounterexample x) :
    10 ^ cert.digits ≤ x := by
  rcases carmichael_case_split hx with ⟨_, h27, _⟩ | h27
  · exact le_trans (Nat.pow_le_pow_right (by norm_num) (min_le_left _ _))
      (case1_bound_from_certificate cert.case1 hx h27)
  · exact le_trans (Nat.pow_le_pow_right (by norm_num) (min_le_right _ _))
      (case2_bound_from_certificate cert.case2 hx h27)

/-- Strict version of `carmichael_bound_from_certificate` when `0 < cert.digits`. -/
theorem carmichael_bound_strict_from_certificate (cert : CarmichaelBoundCertificate)
    (hD : 0 < cert.digits) {x : ℕ} (hx : IsCarmichaelCounterexample x) :
    10 ^ cert.digits < x := by
  have hD1 : 0 < cert.case1.digits := lt_of_lt_of_le hD (min_le_left _ _)
  have hD2 : 0 < cert.case2.digits := lt_of_lt_of_le hD (min_le_right _ _)
  rcases carmichael_case_split hx with ⟨_, h27, _⟩ | h27
  · have hS : ∀ p ∈ cert.case1.chunks.biUnion cert.case1.chunkPrimes,
        Nat.Prime p ∧ 5 ≤ p ∧ p ^ 2 ∣ x := by
      intro p hp
      rcases Finset.mem_biUnion.mp hp with ⟨c, hc, hpc⟩
      exact forcedCase1_sound hx h27 (cert.case1.allForced c hc p hpc)
    have hdvd : (4 * 9) * (∏ c ∈ cert.case1.chunks,
        (∏ p ∈ cert.case1.chunkPrimes c, p) ^ 2) ∣ x := by
      rw [prod_chunk_sq_eq_biUnion cert.case1.chunks cert.case1.chunkPrimes
        cert.case1.pairwiseDisjoint]
      exact base_mul_prod_sq_dvd_case1 hx _ hS
    exact lt_of_le_of_lt (Nat.pow_le_pow_right (by norm_num) (min_le_left _ _))
      (digit_bound_strict_of_bit_sum hx.1 hdvd cert.case1.hb0 cert.case1.hbc
        cert.case1.hq10 cert.case1.hlog hD1)
  · have hS : ∀ p ∈ cert.case2.chunks.biUnion cert.case2.chunkPrimes,
        Nat.Prime p ∧ 5 ≤ p ∧ p ^ 2 ∣ x := by
      intro p hp
      rcases Finset.mem_biUnion.mp hp with ⟨c, hc, hpc⟩
      exact forcedCase2_sound hx h27 (cert.case2.allForced c hc p hpc)
    have hdvd : (4 * 27) * (∏ c ∈ cert.case2.chunks,
        (∏ p ∈ cert.case2.chunkPrimes c, p) ^ 2) ∣ x := by
      rw [prod_chunk_sq_eq_biUnion cert.case2.chunks cert.case2.chunkPrimes
        cert.case2.pairwiseDisjoint]
      exact base_mul_prod_sq_dvd_case2 hx h27 _ hS
    exact lt_of_le_of_lt (Nat.pow_le_pow_right (by norm_num) (min_le_right _ _))
      (digit_bound_strict_of_bit_sum hx.1 hdvd cert.case2.hb0 cert.case2.hbc
        cert.case2.hq10 cert.case2.hlog hD2)

end CarmichaelTotient

end CaseRules

section Carmichael1922

/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Authors: Tyler B. Hughes
-/
/-!
# Unconditional Carmichael (1922) Lower Bound (`10 ^ 37 ≤ x`, Case II `10 ^ 41 ≤ x`)

Proves unconditionally inside the Lean 4 kernel:
1. Verified structurally recursive binary modular exponentiation (`modPowAux`, `modPowFuel`)
   and Pratt/Lucas primality helper (`prime_of_pratt_cert`) built on `prime_of_lucas_witnesses`.
2. Primality of all 10 Carmichael (1922) primes:
   - Case I (`¬ 27 ∣ x`): `13, 79, 547, 3319, 1854763` (plus universal `7, 43`).
   - Case II (`27 ∣ x`): `19, 127, 2287, 101347, 304039` (plus universal `7, 43`).
3. Every prime in each list satisfies `ForcedCase1` / `ForcedCase2` via `step_6k_plus_1`,
   `step_case1_12k_plus_1`, and `step_case2_18k_plus_1`.
4. Exact divisibility bounds:
   - Case I: `39006985068987641549082746726712092964 ∣ x`, hence `10 ^ 37 ≤ x` (38 digits).
   - Case II: `282933326509039004376060391380922250272332 ∣ x`, hence `10 ^ 41 ≤ x` (42 digits).
5. Unconditional Carmichael (1922) bound: `carmichael_counterexample_ge_10_pow_37`
   (`IsCarmichaelCounterexample x → 10 ^ 37 ≤ x`).
6. Concrete `CarmichaelBoundCertificate` instantiation (`carmichael1922Certificate`) witnessing
   non-vacuity of the `ct-bound-3` certificate bridge (`digits = 37`).
-/

namespace CarmichaelTotient

/-! ## Verified binary modular exponentiation and Pratt/Lucas certificate helper -/

/-- Tail-recursive binary modular exponentiation, structurally recursive on `k : ℕ`. -/
def modPowAux : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, acc, _, _, _ => acc
  | k + 1, acc, base, exp, m =>
    if exp = 0 then acc
    else
      let acc' := if exp % 2 = 1 then (acc * base) % m else acc
      modPowAux k acc' ((base * base) % m) (exp / 2) m

/-- Binary modular exponentiation with explicit step bound `fuel`. -/
def modPowFuel (fuel a e m : ℕ) : ℕ :=
  modPowAux fuel (1 % m) (a % m) e m

/-- Loop invariant for `modPowAux`. -/
theorem modPowAux_eq : ∀ (k acc base exp m : ℕ),
    exp < 2 ^ k →
    modPowAux k (acc % m) base exp m = (acc * base ^ exp) % m
  | 0, acc, base, exp, m, hexp => by
    have h0 : exp = 0 := by simpa using hexp
    subst h0
    simp [modPowAux]
  | k + 1, acc, base, exp, m, hexp => by
    unfold modPowAux
    split_ifs with h0 hodd
    · subst h0
      simp
    · have hdiv : exp / 2 < 2 ^ k := by
        rw [pow_succ'] at hexp
        omega
      have hacc : (acc % m * base) % m = (acc * base) % m := by
        rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
      rw [hacc, modPowAux_eq k (acc * base) ((base * base) % m) (exp / 2) m hdiv]
      have hpow : ((base * base) % m) ^ (exp / 2) % m = (base * base) ^ (exp / 2) % m :=
        (Nat.pow_mod (base * base) (exp / 2) m).symm
      rw [Nat.mul_mod, hpow, ← Nat.mul_mod]
      have hexp_eq : exp = 2 * (exp / 2) + 1 := by omega
      congr 1
      calc
        acc * base * (base * base) ^ (exp / 2)
            = acc * base * (base ^ 2) ^ (exp / 2) := by rw [sq]
        _ = acc * base * base ^ (2 * (exp / 2)) := by rw [← pow_mul]
        _ = acc * (base ^ (2 * (exp / 2)) * base) := by ring
        _ = acc * base ^ (2 * (exp / 2) + 1) := by rw [← pow_succ]
        _ = acc * base ^ exp := by rw [← hexp_eq]
    · have hdiv : exp / 2 < 2 ^ k := by
        rw [pow_succ'] at hexp
        omega
      rw [modPowAux_eq k acc ((base * base) % m) (exp / 2) m hdiv]
      have hpow : ((base * base) % m) ^ (exp / 2) % m = (base * base) ^ (exp / 2) % m :=
        (Nat.pow_mod (base * base) (exp / 2) m).symm
      rw [Nat.mul_mod, hpow, ← Nat.mul_mod]
      have hexp_eq : exp = 2 * (exp / 2) := by omega
      congr 1
      calc
        acc * (base * base) ^ (exp / 2)
            = acc * (base ^ 2) ^ (exp / 2) := by rw [sq]
        _ = acc * base ^ (2 * (exp / 2)) := by rw [← pow_mul]
        _ = acc * base ^ exp := by rw [← hexp_eq]

/-- Correctness of `modPowFuel` whenever `e < 2 ^ fuel`. -/
theorem modPowFuel_eq (fuel a e m : ℕ) (he : e < 2 ^ fuel) :
    modPowFuel fuel a e m = a ^ e % m := by
  unfold modPowFuel
  rw [modPowAux_eq fuel 1 (a % m) e m he, one_mul, ← Nat.pow_mod]

/-- If a prime `q` divides the product of a list of primes `fs`, then `q ∈ fs`. -/
theorem mem_of_prime_dvd_list_prod {q : ℕ} {fs : List ℕ}
    (hq : Nat.Prime q) (hprime : ∀ r ∈ fs, Nat.Prime r) (hdvd : q ∣ fs.prod) :
    q ∈ fs := by
  induction fs with
  | nil =>
    simp only [List.prod_nil] at hdvd
    exact absurd hdvd hq.not_dvd_one
  | cons r rs ih =>
    simp only [List.prod_cons] at hdvd
    rcases hq.dvd_mul.mp hdvd with hqr | hqrs
    · have hr : Nat.Prime r := hprime r (by simp)
      have heq : q = r := (Nat.prime_dvd_prime_iff_eq hq hr).mp hqr
      simp [heq]
    · have hmem : q ∈ rs := ih (fun x hx => hprime x (by simp [hx])) hqrs
      simp [hmem]

/-- Single-witness Pratt/Lucas primality certificate checker proved directly from
`prime_of_lucas_witnesses` and `modPowFuel_eq`. -/
theorem prime_of_pratt_cert (p a fuel : ℕ) (fs : List ℕ)
    (hp : 2 ≤ p)
    (hfuel : p - 1 < 2 ^ fuel)
    (hprod : fs.prod = p - 1)
    (hprime : ∀ q ∈ fs, Nat.Prime q)
    (hfermat : modPowFuel fuel a (p - 1) p = 1)
    (horder : ∀ q ∈ fs, modPowFuel fuel a ((p - 1) / q) p ≠ 1) :
    Nat.Prime p := by
  apply prime_of_lucas_witnesses hp
  intro q hq hqd
  have hqmem : q ∈ fs := mem_of_prime_dvd_list_prod hq hprime (hprod ▸ hqd)
  have hlt : (p - 1) / q < 2 ^ fuel := lt_of_le_of_lt (Nat.div_le_self _ _) hfuel
  refine ⟨a, ?_, ?_⟩
  · rw [← modPowFuel_eq fuel a (p - 1) p hfuel]
    exact hfermat
  · rw [← modPowFuel_eq fuel a ((p - 1) / q) p hlt]
    exact horder q hqmem

/-! ## Primality proofs for all Carmichael (1922) primes -/

theorem prime_7 : Nat.Prime 7 := by norm_num
theorem prime_13 : Nat.Prime 13 := by norm_num
theorem prime_19 : Nat.Prime 19 := by norm_num
theorem prime_43 : Nat.Prime 43 := by norm_num
theorem prime_79 : Nat.Prime 79 := by norm_num
theorem prime_127 : Nat.Prime 127 := by norm_num
theorem prime_547 : Nat.Prime 547 := by norm_num

theorem prime_2287 : Nat.Prime 2287 :=
  prime_of_pratt_cert 2287 19 12 [2, 3, 3, 127]
    (by decide) (by decide) (by decide)
    (by
      intro q hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      · exact Nat.prime_two
      · exact Nat.prime_three
      · exact Nat.prime_three
      · exact prime_127)
    (by decide)
    (by decide)

theorem prime_3319 : Nat.Prime 3319 :=
  prime_of_pratt_cert 3319 6 12 [2, 3, 7, 79]
    (by decide) (by decide) (by decide)
    (by
      intro q hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      · exact Nat.prime_two
      · exact Nat.prime_three
      · exact prime_7
      · exact prime_79)
    (by decide)
    (by decide)

theorem prime_101347 : Nat.Prime 101347 :=
  prime_of_pratt_cert 101347 2 17 [2, 3, 7, 19, 127]
    (by decide) (by decide) (by decide)
    (by
      intro q hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      · exact Nat.prime_two
      · exact Nat.prime_three
      · exact prime_7
      · exact prime_19
      · exact prime_127)
    (by decide)
    (by decide)

theorem prime_304039 : Nat.Prime 304039 :=
  prime_of_pratt_cert 304039 3 19 [2, 3, 3, 7, 19, 127]
    (by decide) (by decide) (by decide)
    (by
      intro q hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      · exact Nat.prime_two
      · exact Nat.prime_three
      · exact Nat.prime_three
      · exact prime_7
      · exact prime_19
      · exact prime_127)
    (by decide)
    (by decide)

theorem prime_1854763 : Nat.Prime 1854763 :=
  prime_of_pratt_cert 1854763 2 21 [2, 3, 7, 13, 43, 79]
    (by decide) (by decide) (by decide)
    (by
      intro q hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      · exact Nat.prime_two
      · exact Nat.prime_three
      · exact prime_7
      · exact prime_13
      · exact prime_43
      · exact prime_79)
    (by decide)
    (by decide)

/-! ## Case I derivation (`¬ 27 ∣ x`) and 38-digit bound (`10 ^ 37 ≤ x`) -/

/-- Carmichael (1922) Case I prime set `{7, 43, 13, 79, 547, 3319, 1854763}`. -/
def carmichaelCase1Primes : Finset ℕ :=
  {7, 43, 13, 79, 547, 3319, 1854763}

theorem forcedCase1_7 : ForcedCase1 7 := by
  have h := ForcedCase1.step6 (K := ∅) (by simp) (by simpa using prime_7)
  simpa using h

theorem forcedCase1_43 : ForcedCase1 43 := by
  have h := ForcedCase1.step6 (K := {7})
    (by intro q hq; simp at hq; subst hq; exact forcedCase1_7)
    (by simpa using prime_43)
  simpa using h

theorem forcedCase1_13 : ForcedCase1 13 := by
  have h := ForcedCase1.step12 (K := ∅) (by simp) (by simpa using prime_13)
  simpa using h

theorem forcedCase1_79 : ForcedCase1 79 := by
  have h := ForcedCase1.step6 (K := {13})
    (by intro q hq; simp at hq; subst hq; exact forcedCase1_13)
    (by simpa using prime_79)
  simpa using h

theorem forcedCase1_547 : ForcedCase1 547 := by
  have h := ForcedCase1.step6 (K := {7, 13})
    (by
      intro q hq
      simp only [Finset.mem_insert, Finset.mem_singleton] at hq
      rcases hq with rfl | rfl
      · exact forcedCase1_7
      · exact forcedCase1_13)
    (by
      have hprod : 6 * (∏ q ∈ ({7, 13} : Finset ℕ), q) + 1 = 547 := by decide
      rw [hprod]
      exact prime_547)
  have hprod : 6 * (∏ q ∈ ({7, 13} : Finset ℕ), q) + 1 = 547 := by decide
  rwa [hprod] at h

theorem forcedCase1_3319 : ForcedCase1 3319 := by
  have h := ForcedCase1.step6 (K := {7, 79})
    (by
      intro q hq
      simp only [Finset.mem_insert, Finset.mem_singleton] at hq
      rcases hq with rfl | rfl
      · exact forcedCase1_7
      · exact forcedCase1_79)
    (by
      have hprod : 6 * (∏ q ∈ ({7, 79} : Finset ℕ), q) + 1 = 3319 := by decide
      rw [hprod]
      exact prime_3319)
  have hprod : 6 * (∏ q ∈ ({7, 79} : Finset ℕ), q) + 1 = 3319 := by decide
  rwa [hprod] at h

theorem forcedCase1_1854763 : ForcedCase1 1854763 := by
  have h := ForcedCase1.step6 (K := {7, 13, 43, 79})
    (by
      intro q hq
      simp only [Finset.mem_insert, Finset.mem_singleton] at hq
      rcases hq with rfl | rfl | rfl | rfl
      · exact forcedCase1_7
      · exact forcedCase1_13
      · exact forcedCase1_43
      · exact forcedCase1_79)
    (by
      have hprod : 6 * (∏ q ∈ ({7, 13, 43, 79} : Finset ℕ), q) + 1 = 1854763 := by decide
      rw [hprod]
      exact prime_1854763)
  have hprod : 6 * (∏ q ∈ ({7, 13, 43, 79} : Finset ℕ), q) + 1 = 1854763 := by decide
  rwa [hprod] at h

theorem forcedCase1_carmichael1922 : ∀ p ∈ carmichaelCase1Primes, ForcedCase1 p := by
  intro p hp
  simp only [carmichaelCase1Primes, Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact forcedCase1_7
  · exact forcedCase1_43
  · exact forcedCase1_13
  · exact forcedCase1_79
  · exact forcedCase1_547
  · exact forcedCase1_3319
  · exact forcedCase1_1854763

/-- Exact 38-digit divisor in Case I (`¬ 27 ∣ x`):
`4 * 9 * 7^2 * 43^2 * 13^2 * 79^2 * 547^2 * 3319^2 * 1854763^2 =
39006985068987641549082746726712092964 ∣ x`. -/
theorem carmichael_case1_exact_dvd {x : ℕ}
    (hx : IsCarmichaelCounterexample x) (h27 : ¬ 27 ∣ x) :
    39006985068987641549082746726712092964 ∣ x := by
  have hdvd := base_mul_prod_sq_dvd_case1 hx carmichaelCase1Primes fun p hp =>
    forcedCase1_sound hx h27 (forcedCase1_carmichael1922 p hp)
  have hval : (4 * 9) * (∏ p ∈ carmichaelCase1Primes, p ^ 2) =
      39006985068987641549082746726712092964 := by decide
  rwa [hval] at hdvd

/-- **Carmichael (1922) Case I bound**: `10 ^ 37 ≤ x` (at least 38 decimal digits). -/
theorem carmichael_case1_ge_10_pow_37 {x : ℕ}
    (hx : IsCarmichaelCounterexample x) (h27 : ¬ 27 ∣ x) :
    10 ^ 37 ≤ x := by
  have hdvd := carmichael_case1_exact_dvd hx h27
  have hle : 39006985068987641549082746726712092964 ≤ x := Nat.le_of_dvd hx.1 hdvd
  have h10 : 10 ^ 37 ≤ 39006985068987641549082746726712092964 := by norm_num
  exact le_trans h10 hle

/-! ## Case II derivation (`27 ∣ x`) and 42-digit bound (`10 ^ 41 ≤ x`) -/

/-- Carmichael (1922) Case II prime set `{7, 43, 19, 127, 2287, 101347, 304039}`. -/
def carmichaelCase2Primes : Finset ℕ :=
  {7, 43, 19, 127, 2287, 101347, 304039}

theorem forcedCase2_7 : ForcedCase2 7 := by
  have h := ForcedCase2.step6 (K := ∅) (by simp) (by simpa using prime_7)
  simpa using h

theorem forcedCase2_43 : ForcedCase2 43 := by
  have h := ForcedCase2.step6 (K := {7})
    (by intro q hq; simp at hq; subst hq; exact forcedCase2_7)
    (by simpa using prime_43)
  simpa using h

theorem forcedCase2_19 : ForcedCase2 19 := by
  have h := ForcedCase2.step18 (K := ∅) (by simp) (by simpa using prime_19)
  simpa using h

theorem forcedCase2_127 : ForcedCase2 127 := by
  have h := ForcedCase2.step18 (K := {7})
    (by intro q hq; simp at hq; subst hq; exact forcedCase2_7)
    (by simpa using prime_127)
  simpa using h

theorem forcedCase2_2287 : ForcedCase2 2287 := by
  have h := ForcedCase2.step18 (K := {127})
    (by intro q hq; simp at hq; subst hq; exact forcedCase2_127)
    (by simpa using prime_2287)
  simpa using h

theorem forcedCase2_101347 : ForcedCase2 101347 := by
  have h := ForcedCase2.step6 (K := {7, 19, 127})
    (by
      intro q hq
      simp only [Finset.mem_insert, Finset.mem_singleton] at hq
      rcases hq with rfl | rfl | rfl
      · exact forcedCase2_7
      · exact forcedCase2_19
      · exact forcedCase2_127)
    (by
      have hprod : 6 * (∏ q ∈ ({7, 19, 127} : Finset ℕ), q) + 1 = 101347 := by decide
      rw [hprod]
      exact prime_101347)
  have hprod : 6 * (∏ q ∈ ({7, 19, 127} : Finset ℕ), q) + 1 = 101347 := by decide
  rwa [hprod] at h

theorem forcedCase2_304039 : ForcedCase2 304039 := by
  have h := ForcedCase2.step18 (K := {7, 19, 127})
    (by
      intro q hq
      simp only [Finset.mem_insert, Finset.mem_singleton] at hq
      rcases hq with rfl | rfl | rfl
      · exact forcedCase2_7
      · exact forcedCase2_19
      · exact forcedCase2_127)
    (by
      have hprod : 18 * (∏ q ∈ ({7, 19, 127} : Finset ℕ), q) + 1 = 304039 := by decide
      rw [hprod]
      exact prime_304039)
  have hprod : 18 * (∏ q ∈ ({7, 19, 127} : Finset ℕ), q) + 1 = 304039 := by decide
  rwa [hprod] at h

theorem forcedCase2_carmichael1922 : ∀ p ∈ carmichaelCase2Primes, ForcedCase2 p := by
  intro p hp
  simp only [carmichaelCase2Primes, Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact forcedCase2_7
  · exact forcedCase2_43
  · exact forcedCase2_19
  · exact forcedCase2_127
  · exact forcedCase2_2287
  · exact forcedCase2_101347
  · exact forcedCase2_304039

/-- Exact 42-digit divisor in Case II (`27 ∣ x`):
`4 * 27 * 7^2 * 43^2 * 19^2 * 127^2 * 2287^2 * 101347^2 * 304039^2 =
282933326509039004376060391380922250272332 ∣ x`. -/
theorem carmichael_case2_exact_dvd {x : ℕ}
    (hx : IsCarmichaelCounterexample x) (h27 : 27 ∣ x) :
    282933326509039004376060391380922250272332 ∣ x := by
  have hdvd := base_mul_prod_sq_dvd_case2 hx h27 carmichaelCase2Primes fun p hp =>
    forcedCase2_sound hx h27 (forcedCase2_carmichael1922 p hp)
  have hval : (4 * 27) * (∏ p ∈ carmichaelCase2Primes, p ^ 2) =
      282933326509039004376060391380922250272332 := by decide
  rwa [hval] at hdvd

/-- **Carmichael (1922) Case II bound**: `10 ^ 41 ≤ x` (at least 42 decimal digits). -/
theorem carmichael_case2_ge_10_pow_41 {x : ℕ}
    (hx : IsCarmichaelCounterexample x) (h27 : 27 ∣ x) :
    10 ^ 41 ≤ x := by
  have hdvd := carmichael_case2_exact_dvd hx h27
  have hle : 282933326509039004376060391380922250272332 ≤ x := Nat.le_of_dvd hx.1 hdvd
  have h10 : 10 ^ 41 ≤ 282933326509039004376060391380922250272332 := by norm_num
  exact le_trans h10 hle

/-! ## Unconditional Carmichael (1922) 38-digit lower bound -/

/-- **Unconditional Carmichael (1922) lower bound**:
Every Carmichael totient counterexample satisfies `10 ^ 37 ≤ x` (at least 38 decimal digits). -/
theorem carmichael_counterexample_ge_10_pow_37 {x : ℕ}
    (hx : IsCarmichaelCounterexample x) :
    10 ^ 37 ≤ x := by
  rcases carmichael_case_split hx with ⟨_, h27, _⟩ | h27
  · exact carmichael_case1_ge_10_pow_37 hx h27
  · exact le_trans (by norm_num : 10 ^ 37 ≤ 10 ^ 41) (carmichael_case2_ge_10_pow_41 hx h27)

/-! ## Concrete `CarmichaelBoundCertificate` instantiation (non-vacuity witness) -/

/-- Concrete instantiation of `CarmichaelBoundCertificate` using Carmichael's (1922) prime sets
and `10 ^ 3 < 2 ^ 10`, certifying `digits = 37` (`10 ^ 37 < x`) through the exact same
certificate interface used to model `ct-bound-3`. -/
def carmichael1922Certificate : CarmichaelBoundCertificate where
  case1 :=
    { ι := Unit
      chunks := {()}
      chunkPrimes := fun _ => carmichaelCase1Primes
      pairwiseDisjoint := by
        intro a ha b hb hab
        exact False.elim (hab (Subsingleton.elim a b))
      allForced := fun _ _ p hp => forcedCase1_carmichael1922 p hp
      b0 := 5
      hb0 := by norm_num
      bc := fun _ => 119
      hbc := fun _ _ => by decide
      p10 := 3
      q10 := 10
      hq10 := by norm_num
      hlog := by norm_num }
  case2 :=
    { ι := Unit
      chunks := {()}
      chunkPrimes := fun _ => carmichaelCase2Primes
      pairwiseDisjoint := by
        intro a ha b hb hab
        exact False.elim (hab (Subsingleton.elim a b))
      allForced := fun _ _ p hp => forcedCase2_carmichael1922 p hp
      b0 := 6
      hb0 := by norm_num
      bc := fun _ => 130
      hbc := fun _ _ => by decide
      p10 := 3
      q10 := 10
      hq10 := by norm_num
      hlog := by norm_num }

theorem carmichael1922Certificate_digits : carmichael1922Certificate.digits = 37 := by
  simp [carmichael1922Certificate, CarmichaelBoundCertificate.digits,
    Case1Certificate.digits, Case2Certificate.digits]

/-- Alternative strict derivation `10 ^ 37 < x` directly via `carmichael1922Certificate`
and `carmichael_bound_strict_from_certificate`. -/
theorem carmichael_counterexample_gt_10_pow_37 {x : ℕ}
    (hx : IsCarmichaelCounterexample x) :
    10 ^ 37 < x := by
  have h := carmichael_bound_strict_from_certificate carmichael1922Certificate
    (by rw [carmichael1922Certificate_digits]; omega) hx
  rwa [carmichael1922Certificate_digits] at h

end CarmichaelTotient

end Carmichael1922

section StructuralAndPomerance

/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Authors: Tyler B. Hughes
-/
/-!
# Pomerance's Criterion, Klee's Reduced Counterexamples, and Erdős's Multiplication Theorem

Formalizes structural and valence-multiplication theorems for Euler's totient function and
Carmichael's Totient Conjecture:

1. **Exact `p`-adic valuation of `φ(n)`** (`totient_factorization_eq` and `prime_dvd_totient_iff`):
   For `n ≠ 0` and prime `p`,
   `v_p(φ(n)) = (v_p(n) - 1) + ∑_{q ∈ primeFactors(n) \ {p}} v_p(q - 1)`,
   hence `p ∣ φ(n) ↔ p ^ 2 ∣ n ∨ ∃ q ∈ n.primeFactors, p ∣ q - 1`.
2. **Pomerance's (1974) Sufficient Condition** (`pomerance_sufficient_condition`, Proc. AMS 43):
   If `0 < x` and `∀ p, p.Prime → (p - 1) ∣ φ(x) → p ^ 2 ∣ x`, then `IsCarmichaelCounterexample x`
   (`A(φ(x)) = 1`), together with the exclusion corollary
   `pomerance_conjecture_excludes_pomerance_numbers`.
3. **Klee's (1947) Reduced & Minimal Counterexample Theorems** (Bull. AMS 53, Theorem 2 &
   Corollary 2.1):
   - Every counterexample has a reduced counterexample divisor (`exists_reduced_counterexample_dvd`),
     and if any counterexample exists there is a minimal one (`exists_minimal_counterexample`).
   - `not_eight_dvd_of_reduced` / `exact_four_dvd_of_reduced`: every reduced (hence every minimal)
     counterexample satisfies `4 ∣ x ∧ ¬ 8 ∣ x` (`2 ^ 2 ∥ x`).
   - `not_fermat_prime_dvd_of_reduced`: no prime of the form `2 ^ m + 1` with `2 ≤ m` divides a
     reduced (or minimal) counterexample; in particular `5 ∤ x`, `17 ∤ x`, `257 ∤ x`, `65537 ∤ x`.
4. **Erdős's (1958) Valence-Preserving Fiber Bijection & Counterexample Multiplication**
   (Acta Arith. 4):
   - `erdos_1958_totient_fiber_eq`: for any `m > 0`, `k > 0`, prime `q > k * m + 1`, and prime
     `P = 1 + k * q` such that `1 + j * q` is composite for all other divisors `j ∣ k * m`,
     `φ(y) = (P - 1) * m ↔ ∃ z, φ(z) = m ∧ y = P * z` (exact valence preservation `A((P-1)m) = A(m)`),
     witnessed non-vacuously at `(m, k, q, P) = (1, 2, 5, 11)` (`totient_eq_ten_iff`).
   - `erdos_1958_counterexample_step` & `erdos_1958_infinitude_from_sieve`: multiplying any
     counterexample `x` by such an Erdős prime `P` produces a strictly larger (unreduced)
     counterexample `P * x` with `P ∥ P * x`, yielding infinitely many counterexamples from
     Erdős's Brun-sieve prime supply.
-/

namespace CarmichaelTotient

/-! ## Exact prime-power valuation of `φ(n)` -/

/-- Exact `p`-adic valuation formula for `φ(n)` (`n ≠ 0`, `p` prime):
`(φ(n)).factorization p = (n.factorization p - 1) + ∑ q ∈ n.primeFactors.erase p, (q - 1).factorization p`. -/
theorem totient_factorization_eq {n p : ℕ} (hn : n ≠ 0) (hp : Nat.Prime p) :
    (Nat.totient n).factorization p =
      (n.factorization p - 1) + ∑ q ∈ n.primeFactors.erase p, (q - 1).factorization p := by
  rw [Nat.totient_eq_prod_factorization hn]
  change (∏ q ∈ n.factorization.support, (q ^ (n.factorization q - 1) * (q - 1))).factorization p = _
  rw [Nat.support_factorization]
  have hne : ∀ q ∈ n.primeFactors, q ^ (n.factorization q - 1) * (q - 1) ≠ 0 := by
    intro q hq
    have hqp : Nat.Prime q := Nat.prime_of_mem_primeFactors hq
    have hq2 : 2 ≤ q := hqp.two_le
    exact mul_ne_zero (pow_ne_zero _ hqp.ne_zero) (by omega)
  rw [Nat.factorization_prod hne, Finsupp.finsetSum_apply]
  have hterm_other : ∀ q ∈ n.primeFactors.erase p,
      (q ^ (n.factorization q - 1) * (q - 1)).factorization p = (q - 1).factorization p := by
    intro q hq
    have hq_mem : q ∈ n.primeFactors := Finset.mem_of_mem_erase hq
    have hqp : Nat.Prime q := Nat.prime_of_mem_primeFactors hq_mem
    have hq_ne : q ≠ p := Finset.ne_of_mem_erase hq
    have hq2 : 2 ≤ q := hqp.two_le
    rw [Nat.factorization_mul (pow_ne_zero _ hqp.ne_zero) (by omega), Finsupp.add_apply,
      Nat.factorization_pow, Finsupp.smul_apply, hqp.factorization,
      Finsupp.single_eq_of_ne (Ne.symm hq_ne), smul_zero, zero_add]
  by_cases hmem : p ∈ n.primeFactors
  · rw [← Finset.add_sum_erase _ _ hmem]
    congr 1
    · have hp2 : 2 ≤ p := hp.two_le
      have hpm1_ndvd : ¬ p ∣ p - 1 := by
        intro hd
        have := Nat.le_of_dvd (by omega) hd
        omega
      rw [Nat.factorization_mul (pow_ne_zero _ hp.ne_zero) (by omega), Finsupp.add_apply,
        Nat.factorization_pow, Finsupp.smul_apply, hp.factorization_self, smul_eq_mul, mul_one,
        Nat.factorization_eq_zero_of_not_dvd hpm1_ndvd, add_zero]
    · exact Finset.sum_congr rfl hterm_other
  · have hfp0 : n.factorization p = 0 := by
      rw [Nat.mem_primeFactors] at hmem
      by_contra hne0
      exact hmem ⟨hp, Nat.dvd_of_factorization_pos hne0, hn⟩
    have herase : n.primeFactors.erase p = n.primeFactors := Finset.erase_eq_of_notMem hmem
    rw [hfp0, Nat.zero_sub, zero_add]
    conv_lhs => rw [← herase]
    exact Finset.sum_congr rfl hterm_other

/-- A prime `p` divides `φ(n)` (`n ≠ 0`) if and only if either `p ^ 2 ∣ n` or `p ∣ q - 1` for some
prime factor `q` of `n`. -/
theorem prime_dvd_totient_iff {n p : ℕ} (hn : n ≠ 0) (hp : Nat.Prime p) :
    p ∣ Nat.totient n ↔ p ^ 2 ∣ n ∨ ∃ q ∈ n.primeFactors, p ∣ q - 1 := by
  have htot_pos : 0 < Nat.totient n := Nat.totient_pos.mpr (Nat.pos_of_ne_zero hn)
  have htot_ne : Nat.totient n ≠ 0 := by omega
  have hdvd_iff : p ∣ Nat.totient n ↔ 0 < (Nat.totient n).factorization p := by
    constructor
    · intro hd
      exact hp.factorization_pos_of_dvd htot_ne hd
    · intro hpos
      exact Nat.dvd_of_factorization_pos (by omega)
  rw [hdvd_iff, totient_factorization_eq hn hp]
  constructor
  · intro hpos
    by_cases h1 : 0 < n.factorization p - 1
    · left
      have h2 : 2 ≤ n.factorization p := by omega
      rw [← Nat.factorization_le_iff_dvd (pow_ne_zero 2 hp.ne_zero) hn]
      intro r
      by_cases hr : r = p
      · subst hr
        rw [Nat.factorization_pow, Finsupp.smul_apply, hp.factorization_self]
        simpa using h2
      · rw [Nat.factorization_pow, Finsupp.smul_apply, hp.factorization,
          Finsupp.single_eq_of_ne hr]
        simp
    · right
      have h10 : n.factorization p - 1 = 0 := by omega
      rw [h10, zero_add] at hpos
      obtain ⟨q, hq_erase, hq_pos⟩ := Finset.sum_pos_iff.mp hpos
      have hq_mem : q ∈ n.primeFactors := Finset.mem_of_mem_erase hq_erase
      exact ⟨q, hq_mem, Nat.dvd_of_factorization_pos (by omega)⟩
  · rintro (hsq | ⟨q, hq_mem, hp_qm1⟩)
    · have hle := (Nat.factorization_le_iff_dvd (pow_ne_zero 2 hp.ne_zero) hn).mpr hsq p
      rw [Nat.factorization_pow, Finsupp.smul_apply, hp.factorization_self] at hle
      have h2 : 2 ≤ n.factorization p := by simpa using hle
      omega
    · have hqp : Nat.Prime q := Nat.prime_of_mem_primeFactors hq_mem
      have hq2 : 2 ≤ q := hqp.two_le
      have hq_ne_p : q ≠ p := by
        intro heq
        subst heq
        have := Nat.le_of_dvd (by omega) hp_qm1
        omega
      have hq_erase : q ∈ n.primeFactors.erase p := Finset.mem_erase.mpr ⟨hq_ne_p, hq_mem⟩
      have hfp_pos : 0 < (q - 1).factorization p :=
        hp.factorization_pos_of_dvd (by omega) hp_qm1
      have hsum_pos : 0 < ∑ r ∈ n.primeFactors.erase p, (r - 1).factorization p :=
        lt_of_lt_of_le hfp_pos
          (Finset.single_le_sum (f := fun r => (r - 1).factorization p)
            (fun _ _ => Nat.zero_le _) hq_erase)
      omega

/-! ## Pomerance's (1974) Sufficient Condition and Prime Conjecture Link -/

/-- **Pomerance's Sufficient Condition** (Pomerance, Proc. AMS 43, 1974, Theorem):
If `x > 0` satisfies `(p - 1) ∣ φ(x) → p ^ 2 ∣ x` for every prime `p`, then `x` is a
Carmichael totient counterexample (`A(φ(x)) = 1`). -/
theorem pomerance_sufficient_condition {x : ℕ} (hx : 0 < x)
    (hpom : ∀ p : ℕ, Nat.Prime p → (p - 1) ∣ Nat.totient x → p ^ 2 ∣ x) :
    IsCarmichaelCounterexample x := by
  refine ⟨hx, ?_⟩
  intro y hy
  have htot_pos : 0 < Nat.totient x := Nat.totient_pos.mpr hx
  have hy_pos : 0 < y := by
    by_contra h0
    have hy0 : y = 0 := by omega
    rw [hy0, Nat.totient_zero] at hy
    omega
  have hx_ne : x ≠ 0 := by omega
  have hy_ne : y ≠ 0 := by omega
  by_contra hne
  have hfac_ne : x.factorization ≠ y.factorization := fun h =>
    hne (Nat.eq_of_factorization_eq hy_ne hx_ne fun p =>
      (congrFun (congrArg DFunLike.coe h) p).symm)
  let D := (x.primeFactors ∪ y.primeFactors).filter fun p => x.factorization p ≠ y.factorization p
  have hD_nonempty : D.Nonempty := by
    by_contra hD_empty
    rw [Finset.not_nonempty_iff_eq_empty] at hD_empty
    apply hfac_ne
    ext p
    by_cases hp : p ∈ x.primeFactors ∪ y.primeFactors
    · by_contra hp_ne
      have hmem : p ∈ D := Finset.mem_filter.mpr ⟨hp, hp_ne⟩
      rw [hD_empty] at hmem
      simp at hmem
    · simp only [Finset.mem_union, not_or] at hp
      have hx0 : x.factorization p = 0 := by
        by_contra h
        exact hp.1 (Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors
          (Nat.support_factorization x ▸ Finsupp.mem_support_iff.mpr h),
          Nat.dvd_of_factorization_pos h, hx_ne⟩)
      have hy0 : y.factorization p = 0 := by
        by_contra h
        exact hp.2 (Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors
          (Nat.support_factorization y ▸ Finsupp.mem_support_iff.mpr h),
          Nat.dvd_of_factorization_pos h, hy_ne⟩)
      rw [hx0, hy0]
  let p := D.max' hD_nonempty
  have hpD : p ∈ D := Finset.max'_mem D hD_nonempty
  obtain ⟨hp_union, hp_diff⟩ := Finset.mem_filter.mp hpD
  have hp_prime : Nat.Prime p := by
    rcases Finset.mem_union.mp hp_union with hpx | hpy
    · exact Nat.prime_of_mem_primeFactors hpx
    · exact Nat.prime_of_mem_primeFactors hpy
  have hpm1_dvd : (p - 1) ∣ Nat.totient x := by
    rcases Finset.mem_union.mp hp_union with hpx | hpy
    · have hpx_dvd : p ∣ x := Nat.dvd_of_mem_primeFactors hpx
      have := Nat.totient_dvd_of_dvd hpx_dvd
      rwa [Nat.totient_prime hp_prime] at this
    · have hpy_dvd : p ∣ y := Nat.dvd_of_mem_primeFactors hpy
      have := Nat.totient_dvd_of_dvd hpy_dvd
      rwa [Nat.totient_prime hp_prime, hy] at this
  have hp_sq_x : p ^ 2 ∣ x := hpom p hp_prime hpm1_dvd
  have hfx_ge2 : 2 ≤ x.factorization p := by
    have hle := (Nat.factorization_le_iff_dvd (pow_ne_zero 2 hp_prime.ne_zero) hx_ne).mpr hp_sq_x p
    rw [Nat.factorization_pow, Finsupp.smul_apply, hp_prime.factorization_self] at hle
    simpa using hle
  -- Every q > p has equal valuation in x and y, and every q < p has (q - 1).factorization p = 0.
  have hsum_eq :
      (∑ q ∈ x.primeFactors.erase p, (q - 1).factorization p) =
        ∑ q ∈ y.primeFactors.erase p, (q - 1).factorization p := by
    have hfilter_eq :
        (x.primeFactors.erase p).filter (fun q => p < q) =
          (y.primeFactors.erase p).filter (fun q => p < q) := by
      ext q
      simp only [Finset.mem_filter, Finset.mem_erase]
      constructor
      · rintro ⟨⟨hq_ne, hqx⟩, hpq⟩
        refine ⟨⟨hq_ne, ?_⟩, hpq⟩
        have hq_eq : x.factorization q = y.factorization q := by
          by_contra hne_q
          have hqD : q ∈ D := Finset.mem_filter.mpr ⟨Finset.mem_union_left _ hqx, hne_q⟩
          have hle := Finset.le_max' D q hqD
          omega
        have hfx_pos : 0 < x.factorization q :=
          (Nat.prime_of_mem_primeFactors hqx).factorization_pos_of_dvd hx_ne
            (Nat.dvd_of_mem_primeFactors hqx)
        have hfy_pos : 0 < y.factorization q := by omega
        exact Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hqx,
          Nat.dvd_of_factorization_pos (by omega), hy_ne⟩
      · rintro ⟨⟨hq_ne, hqy⟩, hpq⟩
        refine ⟨⟨hq_ne, ?_⟩, hpq⟩
        have hq_eq : x.factorization q = y.factorization q := by
          by_contra hne_q
          have hqD : q ∈ D := Finset.mem_filter.mpr ⟨Finset.mem_union_right _ hqy, hne_q⟩
          have hle := Finset.le_max' D q hqD
          omega
        have hfy_pos : 0 < y.factorization q :=
          (Nat.prime_of_mem_primeFactors hqy).factorization_pos_of_dvd hy_ne
            (Nat.dvd_of_mem_primeFactors hqy)
        have hfx_pos : 0 < x.factorization q := by omega
        exact Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hqy,
          Nat.dvd_of_factorization_pos (by omega), hx_ne⟩
    have hzero_le : ∀ s : Finset ℕ, (∀ q ∈ s, 2 ≤ q) →
        ∑ q ∈ s, (q - 1).factorization p =
          ∑ q ∈ s.filter (fun q => p < q), (q - 1).factorization p := by
      intro s hs
      rw [← Finset.sum_filter_add_sum_filter_not s (fun q => p < q)]
      suffices h0 : ∑ q ∈ s.filter (fun q => ¬ p < q), (q - 1).factorization p = 0 by
        omega
      refine Finset.sum_eq_zero fun q hq => ?_
      obtain ⟨hqs, hle⟩ := Finset.mem_filter.mp hq
      have hq2 : 2 ≤ q := hs q hqs
      apply Nat.factorization_eq_zero_of_not_dvd
      intro hd
      have := Nat.le_of_dvd (by omega) hd
      omega
    rw [hzero_le (x.primeFactors.erase p) (fun q hq =>
        (Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hq)).two_le),
      hzero_le (y.primeFactors.erase p) (fun q hq =>
        (Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hq)).two_le),
      hfilter_eq]
  have htot_fac : (Nat.totient y).factorization p = (Nat.totient x).factorization p := by
    rw [hy]
  rw [totient_factorization_eq hy_ne hp_prime, totient_factorization_eq hx_ne hp_prime,
    ← hsum_eq] at htot_fac
  have hsub_eq : y.factorization p - 1 = x.factorization p - 1 := by omega
  have hval_eq : x.factorization p = y.factorization p := by omega
  exact hp_diff hval_eq

/-- **Pomerance's Prime Conjecture Excludes Pomerance Numbers** (Pomerance 1974):
If for every finite nonempty set `S` of primes there exists a prime `p ∉ S` with
`(p - 1) ∣ ∏ q ∈ S, q * (q - 1)`, then no `x > 0` satisfies Pomerance's sufficient condition. -/
theorem pomerance_conjecture_excludes_pomerance_numbers
    (hconj : ∀ S : Finset ℕ, S.Nonempty → (∀ q ∈ S, Nat.Prime q) →
      ∃ p : ℕ, Nat.Prime p ∧ p ∉ S ∧ (p - 1) ∣ ∏ q ∈ S, q * (q - 1))
    {x : ℕ} (hx : 0 < x)
    (hpom : ∀ p : ℕ, Nat.Prime p → (p - 1) ∣ Nat.totient x → p ^ 2 ∣ x) :
    False := by
  have hx_ne : x ≠ 0 := by omega
  have h4 : 2 ^ 2 ∣ x := hpom 2 Nat.prime_two (by norm_num)
  have h2mem : 2 ∈ x.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.prime_two, dvd_trans (by norm_num : 2 ∣ 4) h4, hx_ne⟩
  obtain ⟨p, hp, hp_notMem, hpm1⟩ :=
    hconj x.primeFactors ⟨2, h2mem⟩ (fun q hq => Nat.prime_of_mem_primeFactors hq)
  have hprod_dvd : (∏ q ∈ x.primeFactors, q * (q - 1)) ∣ Nat.totient x := by
    rw [Nat.totient_eq_prod_factorization hx_ne]
    change _ ∣ ∏ q ∈ x.factorization.support, (q ^ (x.factorization q - 1) * (q - 1))
    rw [Nat.support_factorization]
    refine Finset.prod_dvd_prod_of_dvd _ _ fun q hq => ?_
    have hqp : Nat.Prime q := Nat.prime_of_mem_primeFactors hq
    have hqm1_dvd : (q - 1) ∣ Nat.totient x := by
      have := Nat.totient_dvd_of_dvd (Nat.dvd_of_mem_primeFactors hq)
      rwa [Nat.totient_prime hqp] at this
    have hq_sq : q ^ 2 ∣ x := hpom q hqp hqm1_dvd
    have hle := (Nat.factorization_le_iff_dvd (pow_ne_zero 2 hqp.ne_zero) hx_ne).mpr hq_sq q
    rw [Nat.factorization_pow, Finsupp.smul_apply, hqp.factorization_self] at hle
    have hfq : 2 ≤ x.factorization q := by simpa using hle
    refine mul_dvd_mul_right ?_ (q - 1)
    simpa using Nat.pow_dvd_pow q (by omega : 1 ≤ x.factorization q - 1)
  have hp_sq : p ^ 2 ∣ x := hpom p hp (dvd_trans hpm1 hprod_dvd)
  have hp_dvd : p ∣ x := dvd_trans (dvd_pow_self p (by norm_num : 2 ≠ 0)) hp_sq
  exact hp_notMem (Nat.mem_primeFactors.mpr ⟨hp, hp_dvd, hx_ne⟩)

/-! ## Klee's (1947) Reduced & Minimal Counterexample Theorems -/

/-- `x` is a **reduced Carmichael counterexample** (Klee 1947, §2) if `x` is a Carmichael
counterexample and no proper divisor of `x` is a Carmichael counterexample. -/
def IsReducedCounterexample (x : ℕ) : Prop :=
  IsCarmichaelCounterexample x ∧ ∀ d : ℕ, d ∣ x → d < x → ¬ IsCarmichaelCounterexample d

/-- `x` is the **minimal Carmichael counterexample** if `x` is a Carmichael counterexample and
no smaller natural number is a Carmichael counterexample. -/
def IsMinimalCounterexample (x : ℕ) : Prop :=
  IsCarmichaelCounterexample x ∧ ∀ y : ℕ, y < x → ¬ IsCarmichaelCounterexample y

/-- Every minimal Carmichael counterexample is reduced. -/
theorem isReduced_of_isMinimal {x : ℕ} (hx : IsMinimalCounterexample x) :
    IsReducedCounterexample x :=
  ⟨hx.1, fun d _ hlt => hx.2 d hlt⟩

/-- If any Carmichael counterexample exists, then a minimal Carmichael counterexample exists. -/
theorem exists_minimal_counterexample (h : ∃ x : ℕ, IsCarmichaelCounterexample x) :
    ∃ x₀ : ℕ, IsMinimalCounterexample x₀ := by
  classical
  exact ⟨Nat.find h, Nat.find_spec h, fun y hy => Nat.find_min h hy⟩

/-- Every Carmichael counterexample has a reduced Carmichael counterexample divisor. -/
theorem exists_reduced_counterexample_dvd :
    ∀ x : ℕ, IsCarmichaelCounterexample x → ∃ d : ℕ, d ∣ x ∧ IsReducedCounterexample d := by
  intro x
  induction x using Nat.strong_induction_on with
  | ind x ih =>
    intro hx
    by_cases hred : ∀ d : ℕ, d ∣ x → d < x → ¬ IsCarmichaelCounterexample d
    · exact ⟨x, dvd_rfl, hx, hred⟩
    · push Not at hred
      obtain ⟨d, hd_dvd, hd_lt, hd_ce⟩ := hred
      obtain ⟨r, hr_dvd, hr_red⟩ := ih d hd_lt hd_ce
      exact ⟨r, dvd_trans hr_dvd hd_dvd, hr_red⟩

/-- **Klee (1947)**: `8` does not divide any reduced Carmichael counterexample. -/
theorem not_eight_dvd_of_reduced {x : ℕ} (hx : IsReducedCounterexample x) : ¬ (8 ∣ x) := by
  rcases hx with ⟨hx_ce, hred⟩
  rintro ⟨k, hk⟩
  have hk_pos : 0 < k := by
    have := hx_ce.1
    omega
  let z := 4 * k
  have hxz : x = 2 * z := by
    dsimp [z]
    omega
  have hz_pos : 0 < z := by omega
  have hz_dvd : z ∣ x := ⟨2, by omega⟩
  have hz_lt : z < x := by omega
  have hnot_z : ¬ IsCarmichaelCounterexample z := hred z hz_dvd hz_lt
  have hex_y : ∃ y : ℕ, Nat.totient y = Nat.totient z ∧ y ≠ z := by
    unfold IsCarmichaelCounterexample at hnot_z
    push Not at hnot_z
    exact hnot_z hz_pos
  obtain ⟨y, hy_tot, hy_ne⟩ := hex_y
  have hx_tot : Nat.totient x = 2 * Nat.totient z := by
    rw [hxz]
    exact Nat.totient_mul_of_dvd ⟨2 * k, by dsimp [z]; ring⟩
  by_cases hy2 : 2 ∣ y
  · have h2y_tot : Nat.totient (2 * y) = Nat.totient x := by
      rw [Nat.totient_mul_of_dvd hy2, hy_tot, hx_tot]
    have h2y_eq : 2 * y = x := hx_ce.2 (2 * y) h2y_tot
    exact hy_ne (by omega)
  · have hy_odd : Odd y := Nat.odd_iff.mpr (by omega)
    have hcop4y : Nat.Coprime 4 y := by
      have hcop2y : Nat.Coprime 2 y := Nat.coprime_two_left.mpr hy_odd
      have : (4 : ℕ) = 2 ^ 2 := by norm_num
      rw [this]
      exact hcop2y.pow_left 2
    have h4y_tot : Nat.totient (4 * y) = Nat.totient x := by
      rw [Nat.totient_mul hcop4y, show Nat.totient 4 = 2 by decide, hy_tot, hx_tot]
    have h4y_eq : 4 * y = x := hx_ce.2 (4 * y) h4y_tot
    apply hy2
    exact ⟨k, by omega⟩

/-- Every reduced Carmichael counterexample is divisible by `4` to the exact first power of `4`
(`4 ∣ x ∧ ¬ 8 ∣ x`, i.e., `2 ^ 2 ∥ x`). -/
theorem exact_four_dvd_of_reduced {x : ℕ} (hx : IsReducedCounterexample x) :
    4 ∣ x ∧ ¬ (8 ∣ x) :=
  ⟨four_dvd_counterexample hx.1, not_eight_dvd_of_reduced hx⟩

/-- **Klee (1947)**: No prime of the form `F = 2 ^ m + 1` with `2 ≤ m` (in
particular, no Fermat prime greater than `3`) divides a reduced Carmichael counterexample. -/
theorem not_fermat_prime_dvd_of_reduced {x m : ℕ} (hx : IsReducedCounterexample x)
    (hm : 2 ≤ m) (hF : Nat.Prime (2 ^ m + 1)) :
    ¬ ((2 ^ m + 1) ∣ x) := by
  have hnot8 : ¬ (8 ∣ x) := not_eight_dvd_of_reduced hx
  rcases hx with ⟨hx_ce, hred⟩
  set F := 2 ^ m + 1
  have h2m_pos : 0 < 2 ^ m := pow_pos (by norm_num) m
  have h2m_ge4 : 4 ≤ 2 ^ m := by
    have := Nat.pow_le_pow_right (by norm_num : 0 < 2) hm
    simpa using this
  have hF_ge5 : 5 ≤ F := by omega
  have hF_sub1 : F - 1 = 2 ^ m := by omega
  have hx_ne : x ≠ 0 := Nat.ne_of_gt hx_ce.1
  intro hFdvd
  let a := x.factorization F
  have ha_pos : 1 ≤ a := hF.factorization_pos_of_dvd hx_ne hFdvd
  have hFa_dvd : F ^ a ∣ x := Nat.ordProj_dvd x F
  let u := x / F ^ a
  have hxu : F ^ a * u = x := Nat.mul_div_cancel' hFa_dvd
  have hcopFu : Nat.Coprime F u := by
    have hndvd : ¬ F ∣ u := Nat.not_dvd_ordCompl hF hx_ne
    exact hF.coprime_iff_not_dvd.mpr hndvd
  have hu_pos : 0 < u := Nat.pos_of_ne_zero fun h0 => by
    rw [h0, mul_zero] at hxu
    exact hx_ne hxu.symm
  have hu_dvd : u ∣ x := ⟨F ^ a, by rw [← hxu, mul_comm]⟩
  have hFa_gt1 : 1 < F ^ a := by
    calc
      1 < F ^ 1 := by simp; omega
      _ ≤ F ^ a := Nat.pow_le_pow_right (by omega) ha_pos
  have hu_lt : u < x := by nlinarith
  have hnot_u : ¬ IsCarmichaelCounterexample u := hred u hu_dvd hu_lt
  have hex_y : ∃ y : ℕ, Nat.totient y = Nat.totient u ∧ y ≠ u := by
    unfold IsCarmichaelCounterexample at hnot_u
    push Not at hnot_u
    exact hnot_u hu_pos
  obtain ⟨y, hy_tot, hy_ne⟩ := hex_y
  have hy_ne0 : y ≠ 0 := by
    intro h0
    rw [h0, Nat.totient_zero] at hy_tot
    have := Nat.totient_pos.mpr hu_pos
    omega
  have hx_tot : Nat.totient x = F ^ (a - 1) * 2 ^ m * Nat.totient u := by
    rw [← hxu, Nat.totient_mul (hcopFu.pow_left a), Nat.totient_prime_pow hF ha_pos, hF_sub1]
  by_cases hFy : F ∣ y
  · let b := y.factorization F
    have hb_pos : 1 ≤ b := hF.factorization_pos_of_dvd hy_ne0 hFy
    have hFb_dvd : F ^ b ∣ y := Nat.ordProj_dvd y F
    let w := y / F ^ b
    have hyw : F ^ b * w = y := Nat.mul_div_cancel' hFb_dvd
    have hcopFw : Nat.Coprime F w :=
      hF.coprime_iff_not_dvd.mpr (Nat.not_dvd_ordCompl hF hy_ne0)
    have hy_tot_eq : Nat.totient y = F ^ (b - 1) * 2 ^ m * Nat.totient w := by
      rw [← hyw, Nat.totient_mul (hcopFw.pow_left b), Nat.totient_prime_pow hF hb_pos, hF_sub1]
    have hcopF2 : Nat.Coprime F 2 := by
      rw [Nat.coprime_primes hF Nat.prime_two]
      omega
    have hab_pos : 1 ≤ a + b - 1 := by omega
    have hab_eq : a + b - 1 - 1 = (a - 1) + (b - 1) := by omega
    by_cases hw2 : 2 ∣ w
    · let y' := F ^ (a + b - 1) * (2 ^ m * w)
      have hcop_y' : Nat.Coprime (F ^ (a + b - 1)) (2 ^ m * w) :=
        ((hcopF2.pow_right m).mul_right hcopFw).pow_left (a + b - 1)
      have h2mw_tot : Nat.totient (2 ^ m * w) = 2 ^ m * Nat.totient w := by
        rw [mul_comm]
        have hpr : ∀ q : ℕ, Nat.Prime q → q ∣ 2 ^ m → q ∣ w := by
          intro q hq hqd
          have hq2 : q = 2 := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp (hq.dvd_of_dvd_pow hqd)
          rwa [hq2]
        rw [totient_mul_of_primes_dvd (2 ^ m) w hpr, mul_comm]
      have hy'_tot : Nat.totient y' = Nat.totient x := by
        dsimp [y']
        rw [Nat.totient_mul hcop_y', Nat.totient_prime_pow hF hab_pos, hF_sub1, h2mw_tot,
          hab_eq, pow_add, hx_tot, ← hy_tot, hy_tot_eq]
        ring
      have hy'_eq : y' = x := hx_ce.2 y' hy'_tot
      apply hnot8
      rw [← hy'_eq]
      refine dvd_mul_of_dvd_right ?_ _
      have h4_dvd_2m : 4 ∣ 2 ^ m := by
        simpa using Nat.pow_dvd_pow 2 hm
      rcases h4_dvd_2m with ⟨c1, hc1⟩
      rcases hw2 with ⟨c2, hc2⟩
      exact ⟨c1 * c2, by rw [hc1, hc2]; ring⟩
    · have hw_odd : Odd w := Nat.odd_iff.mpr (by omega)
      let y' := 2 ^ (m + 1) * (F ^ (a + b - 1) * w)
      have hcop_2_Fw : Nat.Coprime (2 ^ (m + 1)) (F ^ (a + b - 1) * w) := by
        have hcop2w : Nat.Coprime 2 w := Nat.coprime_two_left.mpr hw_odd
        exact ((hcopF2.symm.pow_right (a + b - 1)).mul_right hcop2w).pow_left (m + 1)
      have hy'_tot : Nat.totient y' = Nat.totient x := by
        dsimp [y']
        rw [Nat.totient_mul hcop_2_Fw, Nat.totient_prime_pow Nat.prime_two (by omega),
          Nat.add_sub_cancel, show 2 - 1 = 1 by rfl, mul_one,
          Nat.totient_mul (hcopFw.pow_left (a + b - 1)),
          Nat.totient_prime_pow hF hab_pos, hF_sub1, hab_eq, pow_add,
          hx_tot, ← hy_tot, hy_tot_eq]
        ring
      have hy'_eq : y' = x := hx_ce.2 y' hy'_tot
      apply hnot8
      rw [← hy'_eq]
      refine dvd_mul_of_dvd_left ?_ _
      have h8 : (8 : ℕ) = 2 ^ 3 := by norm_num
      rw [h8]
      exact Nat.pow_dvd_pow 2 (by omega)
  · have hcopFy : Nat.Coprime F y := hF.coprime_iff_not_dvd.mpr hFy
    let y' := F ^ a * y
    have hy'_tot : Nat.totient y' = Nat.totient x := by
      dsimp [y']
      rw [Nat.totient_mul (hcopFy.pow_left a), hy_tot,
        ← Nat.totient_mul (hcopFu.pow_left a), hxu]
    have hy'_eq : F ^ a * y = F ^ a * u := by
      calc
        F ^ a * y = y' := rfl
        _ = x := hx_ce.2 y' hy'_tot
        _ = F ^ a * u := hxu.symm
    have hFa_pos : 0 < F ^ a := pow_pos (by omega) a
    exact hy_ne (Nat.eq_of_mul_eq_mul_left hFa_pos hy'_eq)

/-- Concrete Klee exclusions: `5, 17, 257, 65537` never divide a reduced counterexample. -/
theorem fermat_primes_not_dvd_of_reduced {x : ℕ} (hx : IsReducedCounterexample x) :
    ¬ (5 ∣ x) ∧ ¬ (17 ∣ x) ∧ ¬ (257 ∣ x) ∧ ¬ (65537 ∣ x) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact not_fermat_prime_dvd_of_reduced (m := 2) hx (by omega) (by norm_num)
  · exact not_fermat_prime_dvd_of_reduced (m := 4) hx (by omega) (by norm_num)
  · exact not_fermat_prime_dvd_of_reduced (m := 8) hx (by omega) (by norm_num)
  · have h65537 : Nat.Prime (2 ^ 16 + 1) := by
      have hp : Nat.Prime 65537 :=
        prime_of_pratt_cert 65537 3 17 (List.replicate 16 2)
          (by decide) (by decide) (by decide)
          (fun q hq => by rw [List.mem_replicate] at hq; exact hq.2 ▸ Nat.prime_two)
          (by decide) (by decide)
      simpa using hp
    exact not_fermat_prime_dvd_of_reduced (m := 16) hx (by omega) h65537

/-- Minimal Carmichael counterexample exclusions (`4 ∥ x₀` and `5, 17, 257, 65537 ∤ x₀`). -/
theorem minimal_counterexample_structure {x₀ : ℕ} (hx₀ : IsMinimalCounterexample x₀) :
    4 ∣ x₀ ∧ ¬ (8 ∣ x₀) ∧ ¬ (5 ∣ x₀) ∧ ¬ (17 ∣ x₀) ∧ ¬ (257 ∣ x₀) ∧ ¬ (65537 ∣ x₀) := by
  have hred := isReduced_of_isMinimal hx₀
  obtain ⟨h4, h8⟩ := exact_four_dvd_of_reduced hred
  obtain ⟨h5, h17, h257, h65537⟩ := fermat_primes_not_dvd_of_reduced hred
  exact ⟨h4, h8, h5, h17, h257, h65537⟩

/-! ## Erdős's (1958) Valence-Preserving Fiber Bijection & Multiplication Theorem -/

/-- Exact criterion for `P * x` (`P` prime, `P ∤ x`, `P ∤ φ(x)`) to be a Carmichael
counterexample when `x` is one: `P * x` is a counterexample iff every preimage of
`(P - 1) * φ(x)` is divisible by `P`. -/
theorem erdos_mul_prime_counterexample_iff {x P : ℕ}
    (hx : IsCarmichaelCounterexample x)
    (hP : Nat.Prime P)
    (hPx : ¬ P ∣ x)
    (hPtot : ¬ P ∣ Nat.totient x) :
    IsCarmichaelCounterexample (P * x) ↔
      ∀ y : ℕ, Nat.totient y = (P - 1) * Nat.totient x → P ∣ y := by
  have hcopPx : Nat.Coprime P x := hP.coprime_iff_not_dvd.mpr hPx
  have hPx_tot : Nat.totient (P * x) = (P - 1) * Nat.totient x := by
    rw [Nat.totient_mul hcopPx, Nat.totient_prime hP]
  constructor
  · intro hce y hy
    have hy_eq : y = P * x := hce.2 y (hy.trans hPx_tot.symm)
    exact hy_eq ▸ dvd_mul_right P x
  · intro hdiv
    refine ⟨mul_pos hP.pos hx.1, ?_⟩
    intro y hy
    rw [hPx_tot] at hy
    obtain ⟨z, rfl⟩ := hdiv y hy
    have hPz : ¬ P ∣ z := by
      intro hPz_dvd
      have htot_mul : Nat.totient (P * z) = P * Nat.totient z :=
        Nat.totient_mul_of_dvd hPz_dvd
      rw [htot_mul] at hy
      have hPdvd_prod : P ∣ (P - 1) * Nat.totient x := ⟨Nat.totient z, hy.symm⟩
      rcases hP.dvd_mul.mp hPdvd_prod with hPPm1 | hPtx
      · have hP2 : 2 ≤ P := hP.two_le
        have := Nat.le_of_dvd (by omega) hPPm1
        omega
      · exact hPtot hPtx
    have hcopPz : Nat.Coprime P z := hP.coprime_iff_not_dvd.mpr hPz
    rw [Nat.totient_mul hcopPz, Nat.totient_prime hP] at hy
    have hPm1_pos : 0 < P - 1 := by
      have := hP.two_le
      omega
    have hz_tot : Nat.totient z = Nat.totient x := Nat.eq_of_mul_eq_mul_left hPm1_pos hy
    rw [hx.2 z hz_tot]

/-- **Erdős's (1958) Valence-Preserving Fiber Bijection** (Acta Arith. 4):
For any `m > 0`, `k > 0`, prime `q > k * m + 1`, and prime `P = 1 + k * q` such that
`1 + j * q` is composite for all divisors `j ∣ k * m` with `j ≠ k`, the totient fiber of
`(P - 1) * m = k * q * m` is in exact bijection with the totient fiber of `m` via `z ↦ P * z`. -/
theorem erdos_1958_totient_fiber_eq {m k q y : ℕ}
    (hm : 0 < m)
    (hk : 0 < k)
    (hq : Nat.Prime q)
    (hq_gt : k * m + 1 < q)
    (hP : Nat.Prime (1 + k * q))
    (hexcl : ∀ j : ℕ, j ∣ k * m → j ≠ k → ¬ Nat.Prime (1 + j * q)) :
    Nat.totient y = k * q * m ↔ ∃ z : ℕ, Nat.totient z = m ∧ y = (1 + k * q) * z := by
  set P := 1 + k * q
  have hkm_pos : 0 < k * m := mul_pos hk hm
  have hP_sub1 : P - 1 = k * q := by dsimp [P]; omega
  constructor
  · intro hy
    have hy_ne0 : y ≠ 0 := by
      intro h0
      rw [h0, Nat.totient_zero] at hy
      have := mul_pos (mul_pos hk hq.pos) hm
      omega
    have hq_dvd_tot : q ∣ Nat.totient y := ⟨k * m, by rw [hy]; ring⟩
    have hPy : P ∣ y := by
      rcases (prime_dvd_totient_iff hy_ne0 hq).mp hq_dvd_tot with hq_sq | ⟨Q, hQ_mem, hq_Qm1⟩
      · exfalso
        have htot_q2 : Nat.totient (q ^ 2) ∣ Nat.totient y := Nat.totient_dvd_of_dvd hq_sq
        rw [Nat.totient_prime_pow hq (by norm_num), pow_one, hy] at htot_q2
        have hqm1_dvd : q - 1 ∣ k * m := by
          rcases htot_q2 with ⟨t, ht⟩
          refine ⟨t, ?_⟩
          have h1 : q * (k * m) = q * ((q - 1) * t) := by
            calc
              q * (k * m) = k * q * m := by ring
              _ = q * (q - 1) * t := ht
              _ = q * ((q - 1) * t) := by ring
          exact Nat.eq_of_mul_eq_mul_left hq.pos h1
        have hle := Nat.le_of_dvd hkm_pos hqm1_dvd
        omega
      · have hQp : Nat.Prime Q := Nat.prime_of_mem_primeFactors hQ_mem
        have hQ_dvd_y : Q ∣ y := Nat.dvd_of_mem_primeFactors hQ_mem
        rcases hq_Qm1 with ⟨j, hj⟩
        have hQ2 : 2 ≤ Q := hQp.two_le
        have hj_pos : 0 < j := by
          by_contra hj0
          have hjz : j = 0 := by omega
          rw [hjz, mul_zero] at hj
          omega
        have hQ_eq : Q = 1 + j * q := by
          have hj' : Q - 1 = j * q := by rw [hj, mul_comm]
          omega
        have hQm1_dvd : Q - 1 ∣ Nat.totient y := by
          have := Nat.totient_dvd_of_dvd hQ_dvd_y
          rwa [Nat.totient_prime hQp] at this
        rw [hj, hy] at hQm1_dvd
        have hj_dvd : j ∣ k * m := by
          rcases hQm1_dvd with ⟨t, ht⟩
          refine ⟨t, ?_⟩
          have h1 : q * (k * m) = q * (j * t) := by
            calc
              q * (k * m) = k * q * m := by ring
              _ = q * j * t := ht
              _ = q * (j * t) := by ring
          exact Nat.eq_of_mul_eq_mul_left hq.pos h1
        have hjk : j = k := by
          by_contra hne
          exact hexcl j hj_dvd hne (hQ_eq ▸ hQp)
        subst hjk
        have hQP : Q = P := by dsimp [P]; omega
        rwa [← hQP]
    rcases hPy with ⟨z, rfl⟩
    have hPz : ¬ P ∣ z := by
      intro hPz_dvd
      have htot_mul : Nat.totient (P * z) = P * Nat.totient z :=
        Nat.totient_mul_of_dvd hPz_dvd
      rw [htot_mul] at hy
      have hPdvd : P ∣ k * q * m := ⟨Nat.totient z, hy.symm⟩
      have hcop_P_kq : Nat.Coprime P (k * q) := by
        dsimp [P]
        simp [add_comm]
      have hPdvd_m : P ∣ m := hcop_P_kq.dvd_of_dvd_mul_left hPdvd
      have hle := Nat.le_of_dvd hm hPdvd_m
      have hP_gt_m : m < P := by
        dsimp [P]
        nlinarith
      omega
    have hcopPz : Nat.Coprime P z := hP.coprime_iff_not_dvd.mpr hPz
    rw [Nat.totient_mul hcopPz, Nat.totient_prime hP, hP_sub1] at hy
    have hkq_pos : 0 < k * q := mul_pos hk hq.pos
    exact ⟨z, Nat.eq_of_mul_eq_mul_left hkq_pos hy, rfl⟩
  · rintro ⟨z, hz_tot, rfl⟩
    have hPz : ¬ P ∣ z := by
      intro hPz_dvd
      have hPm1_dvd : P - 1 ∣ Nat.totient z := by
        have := Nat.totient_dvd_of_dvd hPz_dvd
        rwa [Nat.totient_prime hP] at this
      rw [hP_sub1, hz_tot] at hPm1_dvd
      have hle := Nat.le_of_dvd hm hPm1_dvd
      nlinarith
    have hcopPz : Nat.Coprime P z := hP.coprime_iff_not_dvd.mpr hPz
    rw [Nat.totient_mul hcopPz, Nat.totient_prime hP, hP_sub1, hz_tot]

/-- Concrete non-vacuity witness for `erdos_1958_totient_fiber_eq` at `(m, k, q, P) = (1, 2, 5, 11)`:
`φ(y) = 10 ↔ y = 11 ∨ y = 22`. -/
theorem totient_eq_ten_iff (y : ℕ) : Nat.totient y = 10 ↔ y = 11 ∨ y = 22 := by
  have hbij := erdos_1958_totient_fiber_eq (m := 1) (k := 2) (q := 5) (y := y)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by
      intro j hj hne
      have hj12 : j = 1 ∨ j = 2 := by
        have hle : j ≤ 2 := Nat.le_of_dvd (by norm_num) hj
        have hpos : 0 < j := Nat.pos_of_dvd_of_pos hj (by norm_num)
        omega
      rcases hj12 with rfl | rfl
      · norm_num
      · exact False.elim (hne rfl))
  norm_num at hbij
  rw [hbij]
  constructor
  · rintro ⟨z, hz, rfl⟩
    have hz12 : z = 1 ∨ z = 2 := Nat.totient_eq_one_iff.mp hz
    rcases hz12 with rfl | rfl <;> omega
  · rintro (rfl | rfl)
    · exact ⟨1, by decide, by norm_num⟩
    · exact ⟨2, by decide, by norm_num⟩

/-- **Erdős's (1958) Counterexample Multiplication Step**:
Given a Carmichael counterexample `x` and an Erdős multiplier `(k, q)` for `m = φ(x)`,
`(1 + k * q) * x` is a strictly larger Carmichael counterexample in which `1 + k * q` appears to
the first power (`¬ (1 + k * q) ^ 2 ∣ (1 + k * q) * x`). -/
theorem erdos_1958_counterexample_step {x k q : ℕ}
    (hx : IsCarmichaelCounterexample x)
    (hk : 0 < k)
    (hq : Nat.Prime q)
    (hq_gt : k * Nat.totient x + 1 < q)
    (hP : Nat.Prime (1 + k * q))
    (hexcl : ∀ j : ℕ, j ∣ k * Nat.totient x → j ≠ k → ¬ Nat.Prime (1 + j * q)) :
    IsCarmichaelCounterexample ((1 + k * q) * x) ∧
      x < (1 + k * q) * x ∧
      ¬ ((1 + k * q) ^ 2 ∣ (1 + k * q) * x) := by
  set P := 1 + k * q
  have hm : 0 < Nat.totient x := Nat.totient_pos.mpr hx.1
  have hPx : ¬ P ∣ x := by
    intro hd
    have hPm1_dvd : P - 1 ∣ Nat.totient x := by
      have := Nat.totient_dvd_of_dvd hd
      rwa [Nat.totient_prime hP] at this
    have hle := Nat.le_of_dvd hm hPm1_dvd
    have : P - 1 = k * q := by dsimp [P]; omega
    nlinarith
  have hcopPx : Nat.Coprime P x := hP.coprime_iff_not_dvd.mpr hPx
  have hPx_tot : Nat.totient (P * x) = k * q * Nat.totient x := by
    have hPsub : P - 1 = k * q := by dsimp [P]; omega
    rw [Nat.totient_mul hcopPx, Nat.totient_prime hP, hPsub]
  refine ⟨⟨mul_pos hP.pos hx.1, ?_⟩, ?_, ?_⟩
  · intro y hy
    rw [hPx_tot] at hy
    obtain ⟨z, hz_tot, rfl⟩ :=
      (erdos_1958_totient_fiber_eq hm hk hq hq_gt hP hexcl).mp hy
    rw [hx.2 z hz_tot]
  · have hP2 : 2 ≤ P := hP.two_le
    have hx_pos : 0 < x := hx.1
    nlinarith
  · intro hsq
    rw [sq, mul_dvd_mul_iff_left hP.ne_zero] at hsq
    exact hPx hsq

/-- **Erdős's (1958) Infinitude Theorem from Sieve Supply**:
Under the existence of arbitrarily large Erdős multipliers `(k, q)` (proved in Erdős 1958 by
Brun's sieve), the existence of a single Carmichael counterexample implies infinitely many
Carmichael counterexamples. -/
theorem erdos_1958_infinitude_from_sieve
    (hsieve : ∀ m B : ℕ, 0 < m → ∃ k q : ℕ, 0 < k ∧ Nat.Prime q ∧ k * m + 1 < q ∧
      B < 1 + k * q ∧ Nat.Prime (1 + k * q) ∧
      ∀ j : ℕ, j ∣ k * m → j ≠ k → ¬ Nat.Prime (1 + j * q))
    (hex : ∃ x : ℕ, IsCarmichaelCounterexample x) :
    Set.Infinite {x : ℕ | IsCarmichaelCounterexample x} := by
  rcases hex with ⟨x₀, hx₀⟩
  apply Set.infinite_of_forall_exists_gt
  intro n
  have hm : 0 < Nat.totient x₀ := Nat.totient_pos.mpr hx₀.1
  obtain ⟨k, q, hk, hq, hq_gt, hB, hP, hexcl⟩ := hsieve (Nat.totient x₀) n hm
  obtain ⟨hce, _, _⟩ := erdos_1958_counterexample_step hx₀ hk hq hq_gt hP hexcl
  refine ⟨(1 + k * q) * x₀, hce, ?_⟩
  have hx₀_pos : 1 ≤ x₀ := hx₀.1
  nlinarith

end CarmichaelTotient

end StructuralAndPomerance

section ValuationTree

/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Authors: Tyler B. Hughes
-/
/-!
# Multi-Branch Valuation Case Trees & Ford's `k = 10` Divisible-Preimage Descent (`K = 50` / `K = 60`)

Formalizes two tightly coupled multi-branch valuation descent frameworks:

## Part I: Multi-Branch Valuation Case Trees for Carmichael Counterexamples
1. `ExactPowDvd p a x` (`p ^ a ∥ x`): `p ^ a ∣ x ∧ ¬ p ^ (a + 1) ∣ x`, binary split completeness
   (`exactPowDvd_or_succ_pow_dvd`), and unitary-divisor synthesis (`unitary_of_exactPowDvd_finset`).
2. `ford_product_split_counterexample`: Multi-prime product generalization of Ford's Lemma 7.2
   Step 1 — if `∏_{P ∈ S} (P - 1) = e * φ(d)` for a nonempty set `S` of primes, then `∃ P ∈ S, P ∣ x`.
3. `CarmichaelValuationTree` & `carmichaelValuationTree_sound`: General multi-branch valuation
   tree supporting leaf lower bounds, unitary-divisor square forcing, binary prime-power splits
   (`p ^ k ∥ x` vs `p ^ (k + 1) ∣ x`), and multi-prime product splits.
4. `step_case2b_54k_plus_1` & `klee_three_way_case_split`: Klee's (1947) 3-way split on the
   3-adic valuation (`3 ^ 2 ∥ x`, `3 ^ 3 ∥ x`, `3 ^ 4 ∣ x`) with the `54k + 1` rule when `81 ∣ x`.

## Part II: Ford's (1998, §7.3) Divisible-Preimage Question & `k = 10` Descent Tree
1. `IsDivisibleTotientWitness k m`: totient `m` whose positive preimages are all divisible by `k`.
   - `no_k6_witness_implies_carmichael`: Ford's reduction of Carmichael's Conjecture to `k = 6`.
   - `k11_witness_110`, `k9_witness_54`, `k3_witness_54`: Ford's concrete witnesses `m = 110` for
     `k = 11` and `m = 54` for `k ∈ {3, 9}` (non-vacuity of `IsDivisibleTotientWitness`).
2. `k = 10` structural lemmas (`t3-1.md`, `t3-descent-1.md`):
   - `k10_witness_iff` (Proposition 1),
   - `k10_lemma_A` (`4 ∣ x ∧ 25 ∣ x ∧ 40 ∣ m`),
   - `k10_lemma_C_five` & `k10_lemma_C_two` (Lemma C multi-prime product splits),
   - `k10_lemma_B` & `k10_lemma_B2` (Lemmas B & B2 prime-5 and prime-2 analogues with the exact
     `F17-A` parity/5-divisibility guard `¬ 2 ∣ d ∨ t = 0` / `¬ 5 ∣ d ∨ t = 0`),
   - `k10_witness_ge_32000` (Proposition 3: unconditional proof that every `k = 10` witness
     satisfies `32000 ≤ m`).
3. `K10DescentTree`, `K10RungCertificate`, & `k10_bound_from_rung_certificate`:
   Exact soundness and root-enumeration completeness theorem modeling `descent_check.py` (used by
   the pod's `t3-descent-1` `K = 30`, `t3-descent-2` `K = 50` 5,681-root, and `t3-descent-3`
   `K = 60` 8,243-root certificates), together with an unconditional kernel witness
   `k10RungCertificate_4 : K10RungCertificate 4` proving `10 ^ 4 ≤ m`.
-/

namespace CarmichaelTotient

/-! ## Part I: Exact Valuation & Multi-Branch Carmichael Valuation Case Trees -/

/-- Exact prime-power divisibility `p ^ a ∥ x`: `p ^ a ∣ x` and `¬ p ^ (a + 1) ∣ x`. -/
def ExactPowDvd (p a x : ℕ) : Prop :=
  p ^ a ∣ x ∧ ¬ p ^ (a + 1) ∣ x

/-- Binary valuation-split completeness: `p ^ a ∣ x` implies `p ^ a ∥ x` or `p ^ (a + 1) ∣ x`. -/
theorem exactPowDvd_or_succ_pow_dvd {p a x : ℕ} (h : p ^ a ∣ x) :
    ExactPowDvd p a x ∨ p ^ (a + 1) ∣ x := by
  by_cases h1 : p ^ (a + 1) ∣ x
  · exact Or.inr h1
  · exact Or.inl ⟨h, h1⟩

/-- If `x > 0` and `p` is prime, `x` has exact prime-power divisibility at `a = x.factorization p`. -/
theorem exactPowDvd_factorization {p x : ℕ} (hp : Nat.Prime p) (hx : 0 < x) :
    ExactPowDvd p (x.factorization p) x := by
  have hx_ne : x ≠ 0 := Nat.ne_of_gt hx
  refine ⟨Nat.ordProj_dvd x p, ?_⟩
  intro hsucc
  have hle :=
    (Nat.factorization_le_iff_dvd (pow_ne_zero _ hp.ne_zero) hx_ne).mpr hsucc p
  rw [Nat.factorization_pow, Finsupp.smul_apply, hp.factorization_self] at hle
  simp at hle

/-- If `p` is prime and `ExactPowDvd p a x`, then `p ^ a` is a unitary divisor of `x`. -/
theorem coprime_div_of_exactPowDvd {p a x : ℕ} (hp : Nat.Prime p) (h : ExactPowDvd p a x) :
    Nat.Coprime (p ^ a) (x / p ^ a) := by
  have hcop_p : Nat.Coprime p (x / p ^ a) := by
    rw [hp.coprime_iff_not_dvd]
    rintro ⟨t, ht⟩
    apply h.2
    refine ⟨t, ?_⟩
    have hmul : p ^ a * (x / p ^ a) = x := Nat.mul_div_cancel' h.1
    calc
      x = p ^ a * (x / p ^ a) := hmul.symm
      _ = p ^ a * (p * t) := by rw [ht]
      _ = p ^ (a + 1) * t := by rw [pow_succ]; ring
  exact hcop_p.pow_left a

/-- Synthesizing a composite unitary divisor from any finite set `D` of primes with known exact
valuations in `x`. -/
theorem unitary_of_exactPowDvd_finset {D : Finset ℕ} {exp : ℕ → ℕ} {x : ℕ}
    (hD : ∀ p ∈ D, Nat.Prime p ∧ ExactPowDvd p (exp p) x) :
    (∏ p ∈ D, p ^ exp p) ∣ x ∧
      Nat.Coprime (∏ p ∈ D, p ^ exp p) (x / ∏ p ∈ D, p ^ exp p) := by
  have hdvd : (∏ p ∈ D, p ^ exp p) ∣ x := by
    apply finset_prod_dvd_of_nat_coprime
    · intro p hp q hq hpq
      exact ((Nat.coprime_primes (hD p hp).1 (hD q hq).1).mpr hpq).pow (exp p) (exp q)
    · intro p hp
      exact (hD p hp).2.1
  refine ⟨hdvd, ?_⟩
  set d := ∏ p ∈ D, p ^ exp p
  have hdx : d * (x / d) = x := Nat.mul_div_cancel' hdvd
  refine Nat.Coprime.prod_left fun p hp => ?_
  have ⟨hpr, hexact⟩ := hD p hp
  have hcop_p : Nat.Coprime p (x / d) := by
    rw [hpr.coprime_iff_not_dvd]
    rintro ⟨t, ht⟩
    have hp_dvd_d : p ^ exp p ∣ d := Finset.dvd_prod_of_mem (fun q => q ^ exp q) hp
    rcases hp_dvd_d with ⟨r, hr⟩
    apply hexact.2
    refine ⟨r * t, ?_⟩
    have h1 : x = (p ^ exp p * r) * (p * t) := by
      calc
        x = d * (x / d) := hdx.symm
        _ = d * (p * t) := by rw [ht]
        _ = (p ^ exp p * r) * (p * t) := by rw [hr]
    rw [h1, pow_succ]
    ring
  exact hcop_p.pow_left (exp p)

/-- Totient of a product of distinct primes in a `Finset ℕ`. -/
theorem totient_prod_primes {S : Finset ℕ} (hS : ∀ P ∈ S, Nat.Prime P) :
    Nat.totient (∏ P ∈ S, P) = ∏ P ∈ S, (P - 1) := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert P s hPs ih =>
    rw [Finset.prod_insert hPs, Finset.prod_insert hPs]
    have hP : Nat.Prime P := hS P (Finset.mem_insert_self P s)
    have hs : ∀ Q ∈ s, Nat.Prime Q := fun Q hQ => hS Q (Finset.mem_insert_of_mem hQ)
    have hcop : Nat.Coprime P (∏ Q ∈ s, Q) := by
      refine Nat.Coprime.prod_right fun Q hQ => ?_
      exact (Nat.coprime_primes hP (hs Q hQ)).mpr (fun h => hPs (h ▸ hQ))
    rw [Nat.totient_mul hcop, Nat.totient_prime hP, ih hs]

/-- **Multi-Prime Product Generalization of Ford's Lemma 7.2 Step 1**:
If `x` is a Carmichael counterexample, `d` is a unitary divisor of `x`, `e ∣ (x/d)/rad(x/d)`,
and `S` is a nonempty finite set of primes with `∏_{P ∈ S} (P - 1) = e * φ(d)`, then at least
one `P ∈ S` divides `x`. -/
theorem ford_product_split_counterexample {x d e : ℕ} {S : Finset ℕ}
    (hx : IsCarmichaelCounterexample x)
    (hd : d ∣ x)
    (hcop : Nat.Coprime d (x / d))
    (he : e ∣ (x / d) / rad (x / d))
    (hS_ne : S.Nonempty)
    (hS_prime : ∀ P ∈ S, Nat.Prime P)
    (hprod : (∏ P ∈ S, (P - 1)) = e * Nat.totient d) :
    ∃ P ∈ S, P ∣ x := by
  by_contra hall
  push Not at hall
  set w := x / d
  have hdw : d * w = x := Nat.mul_div_cancel' hd
  have hw_pos : 0 < w := Nat.pos_of_ne_zero fun h0 => by
    rw [h0, mul_zero] at hdw
    have := hx.1
    omega
  obtain ⟨hedvd, _, htot_w⟩ := totient_div_of_dvd_div_rad hw_pos he
  have hwe_dvd_x : w / e ∣ x := dvd_trans (Nat.div_dvd_of_dvd hedvd) (hdw ▸ dvd_mul_left w d)
  have hcopS : Nat.Coprime (∏ P ∈ S, P) (w / e) := by
    refine Nat.Coprime.prod_left fun P hP => ?_
    have hndvd : ¬ P ∣ w / e := fun h => hall P hP (dvd_trans h hwe_dvd_x)
    exact (hS_prime P hP).coprime_iff_not_dvd.mpr hndvd
  let y := (∏ P ∈ S, P) * (w / e)
  have hy_tot : Nat.totient y = Nat.totient x := by
    calc
      Nat.totient y = Nat.totient (∏ P ∈ S, P) * Nat.totient (w / e) := Nat.totient_mul hcopS
      _ = (∏ P ∈ S, (P - 1)) * Nat.totient (w / e) := by rw [totient_prod_primes hS_prime]
      _ = (e * Nat.totient d) * Nat.totient (w / e) := by rw [hprod]
      _ = Nat.totient d * (Nat.totient (w / e) * e) := by ring
      _ = Nat.totient d * Nat.totient w := by rw [htot_w]
      _ = Nat.totient (d * w) := (Nat.totient_mul hcop).symm
      _ = Nat.totient x := by rw [hdw]
  have hyx : y = x := hx.2 y hy_tot
  obtain ⟨P₀, hP₀⟩ := hS_ne
  have hP₀_dvd_prod : P₀ ∣ ∏ P ∈ S, P := Finset.dvd_prod_of_mem id hP₀
  exact hall P₀ hP₀ (hyx ▸ dvd_mul_of_dvd_left hP₀_dvd_prod (w / e))

/-- Valuation node constraint `(p, k, exact)` in a multi-branch valuation case tree:
asserts `p` is prime and either `p ^ k ∥ x` (`exact = true`) or `p ^ k ∣ x` (`exact = false`). -/
structure ValConstraint where
  p : ℕ
  k : ℕ
  exact : Bool
  deriving DecidableEq, Repr

/-- Semantics of a `ValConstraint` at a positive integer `x`. -/
def ValConstraint.holds (c : ValConstraint) (x : ℕ) : Prop :=
  Nat.Prime c.p ∧ (if c.exact then ExactPowDvd c.p c.k x else c.p ^ c.k ∣ x)

/-- Regardless of `c.exact`, `c.holds x` implies `c.p ^ c.k ∣ x`. -/
theorem ValConstraint.pow_dvd_of_holds {c : ValConstraint} {x : ℕ} (h : c.holds x) :
    c.p ^ c.k ∣ x := by
  rcases h with ⟨_, hd⟩
  by_cases hex : c.exact
  · simp only [hex, ↓reduceIte] at hd
    exact hd.1
  · simp only [hex, Bool.false_eq_true, ↓reduceIte] at hd
    exact hd

/-- General multi-branch valuation case tree for Carmichael's Totient Conjecture, generalizing
the 2-way Case I/II split and Klee's 3-way split to arbitrary trees of prime-power valuation
splits, unitary-divisor square forcings, and multi-prime product splits. -/
inductive CarmichaelValuationTree : List ValConstraint → ℕ → Prop
  | leaf (st : List ValConstraint) (B : ℕ) (P : Finset ℕ) (exp : ℕ → ℕ) :
      (∀ p ∈ P, ∃ exact, (⟨p, exp p, exact⟩ : ValConstraint) ∈ st) →
      B ≤ (∏ p ∈ P, p ^ exp p) →
      CarmichaelValuationTree st B
  | forceSq (st : List ValConstraint) (B : ℕ) (D : Finset ℕ) (exp : ℕ → ℕ) (e : ℕ) :
      (∀ p ∈ D, (⟨p, exp p, true⟩ : ValConstraint) ∈ st) →
      (∀ x : ℕ, IsCarmichaelCounterexample x → (∀ c ∈ st, c.holds x) →
        let d := ∏ p ∈ D, p ^ exp p
        rad (Nat.totient d) ∣ x ∧ e ∣ (x / d) / rad (x / d)) →
      Nat.Prime (1 + e * Nat.totient (∏ p ∈ D, p ^ exp p)) →
      CarmichaelValuationTree
        (⟨1 + e * Nat.totient (∏ p ∈ D, p ^ exp p), 2, false⟩ :: st) B →
      CarmichaelValuationTree st B
  | powerSplit (st : List ValConstraint) (B : ℕ) (p k : ℕ) :
      (⟨p, k, false⟩ : ValConstraint) ∈ st →
      CarmichaelValuationTree (⟨p, k, true⟩ :: st) B →
      CarmichaelValuationTree (⟨p, k + 1, false⟩ :: st) B →
      CarmichaelValuationTree st B
  | productSplit (st : List ValConstraint) (B : ℕ) (D : Finset ℕ) (exp : ℕ → ℕ)
      (e : ℕ) (S : Finset ℕ) :
      (∀ p ∈ D, (⟨p, exp p, true⟩ : ValConstraint) ∈ st) →
      (∀ x : ℕ, IsCarmichaelCounterexample x → (∀ c ∈ st, c.holds x) →
        let d := ∏ p ∈ D, p ^ exp p
        e ∣ (x / d) / rad (x / d)) →
      S.Nonempty →
      (∀ P ∈ S, Nat.Prime P) →
      (∏ P ∈ S, (P - 1)) = e * Nat.totient (∏ p ∈ D, p ^ exp p) →
      (∀ P ∈ S, CarmichaelValuationTree (⟨P, 1, false⟩ :: st) B) →
      CarmichaelValuationTree st B

/-- **Soundness & Completeness of `CarmichaelValuationTree`**:
Every valid closed `CarmichaelValuationTree` from a satisfied state `st` forces `B ≤ x` for
every Carmichael counterexample `x`. -/
theorem carmichaelValuationTree_sound {st : List ValConstraint} {B x : ℕ}
    (hx : IsCarmichaelCounterexample x)
    (htree : CarmichaelValuationTree st B)
    (hst : ∀ c ∈ st, c.holds x) :
    B ≤ x := by
  induction htree with
  | leaf st B P exp hmem hBle =>
    have hdvd : (∏ p ∈ P, p ^ exp p) ∣ x := by
      apply finset_prod_dvd_of_nat_coprime
      · intro p hp q hq hpq
        obtain ⟨ex1, hm1⟩ := hmem p hp
        obtain ⟨ex2, hm2⟩ := hmem q hq
        exact ((Nat.coprime_primes (hst _ hm1).1 (hst _ hm2).1).mpr hpq).pow (exp p) (exp q)
      · intro p hp
        obtain ⟨ex, hm⟩ := hmem p hp
        exact ValConstraint.pow_dvd_of_holds (hst _ hm)
    exact le_trans hBle (Nat.le_of_dvd hx.1 hdvd)
  | forceSq st B D exp e hD hside hP _ ih =>
    have hD_exact : ∀ p ∈ D, Nat.Prime p ∧ ExactPowDvd p (exp p) x := by
      intro p hp
      have hc := hst _ (hD p hp)
      exact ⟨hc.1, by simpa [ValConstraint.holds] using hc.2⟩
    obtain ⟨hd_dvd, hd_cop⟩ := unitary_of_exactPowDvd_finset hD_exact
    obtain ⟨hrad, he⟩ := hside x hx hst
    have hsq := ford_lemma_7_2 hx hd_dvd hd_cop hrad he hP
    apply ih
    intro c hc
    rcases List.mem_cons.mp hc with rfl | hc'
    · exact ⟨hP, hsq⟩
    · exact hst c hc'
  | powerSplit st B p k hmem _ _ ihExact ihSucc =>
    have hc := hst _ hmem
    have hpk : p ^ k ∣ x := ValConstraint.pow_dvd_of_holds hc
    rcases exactPowDvd_or_succ_pow_dvd hpk with hexact | hsucc
    · apply ihExact
      intro c hc'
      rcases List.mem_cons.mp hc' with rfl | htail
      · exact ⟨hc.1, hexact⟩
      · exact hst c htail
    · apply ihSucc
      intro c hc'
      rcases List.mem_cons.mp hc' with rfl | htail
      · exact ⟨hc.1, hsucc⟩
      · exact hst c htail
  | productSplit st B D exp e S hD hside hSne hSprime hprod _ ih =>
    have hD_exact : ∀ p ∈ D, Nat.Prime p ∧ ExactPowDvd p (exp p) x := by
      intro p hp
      have hc := hst _ (hD p hp)
      exact ⟨hc.1, by simpa [ValConstraint.holds] using hc.2⟩
    obtain ⟨hd_dvd, hd_cop⟩ := unitary_of_exactPowDvd_finset hD_exact
    have he := hside x hx hst
    obtain ⟨P, hPS, hPdvd⟩ :=
      ford_product_split_counterexample hx hd_dvd hd_cop he hSne hSprime hprod
    apply ih P hPS
    intro c hc
    rcases List.mem_cons.mp hc with rfl | htail
    · exact ⟨hSprime P hPS, by simpa using hPdvd⟩
    · exact hst c htail

/-- In Case II (`27 ∣ x`), `19 ^ 2 ∣ x`. -/
theorem nineteen_sq_dvd_case2 {x : ℕ} (hx : IsCarmichaelCounterexample x) (h27 : 27 ∣ x) :
    19 ^ 2 ∣ x := by
  have h := step_case2_18k_plus_1 (x := x) (K := ∅) hx h27 (by simp) (by norm_num)
  simpa using h

/-- **Klee (1947) Case III step rule `54k + 1`** (when `81 ∣ x`, using `d = 1, e = 54k`):
For any finite set `K` of primes `≥ 5` whose squares divide `x`, if `54 * (∏ p ∈ K, p) + 1`
is prime then its square divides `x`. -/
theorem step_case2b_54k_plus_1 {x : ℕ} {K : Finset ℕ}
    (hx : IsCarmichaelCounterexample x)
    (h81 : 81 ∣ x)
    (hK : ∀ p ∈ K, Nat.Prime p ∧ 5 ≤ p ∧ p ^ 2 ∣ x)
    (hP : Nat.Prime (54 * (∏ p ∈ K, p) + 1)) :
    (54 * (∏ p ∈ K, p) + 1) ^ 2 ∣ x := by
  set k := ∏ p ∈ K, p
  have h4 : 2 ^ (1 + 1) ∣ x := by simpa using four_dvd_counterexample hx
  have h2 : 2 ∣ x / rad x := by simpa using prime_pow_dvd_div_rad hx.1 Nat.prime_two h4
  have h27 : 27 ∣ x / rad x := by
    have h34 : 3 ^ (3 + 1) ∣ x := by simpa using h81
    simpa using prime_pow_dvd_div_rad hx.1 Nat.prime_three h34
  have h54 : 54 ∣ x / rad x := by
    have := (by decide : Nat.Coprime 2 27).mul_dvd_of_dvd_of_dvd h2 h27
    norm_num at this
    exact this
  have hk : k ∣ x / rad x :=
    prod_primes_dvd_div_rad hx.1 fun p hp => ⟨(hK p hp).1, (hK p hp).2.2⟩
  have ⟨hcop2, hcop3⟩ := coprime_of_primes_ge_five fun p hp => ⟨(hK p hp).1, (hK p hp).2.1⟩
  have hcop54 : Nat.Coprime 54 k := by
    have : (54 : ℕ) = 2 * 3 ^ 3 := by norm_num
    rw [this]
    exact hcop2.mul_left (hcop3.pow_left 3)
  have h54k : 54 * k ∣ x / rad x := hcop54.mul_dvd_of_dvd_of_dvd h54 hk
  have hP' : Nat.Prime (1 + (54 * k) * Nat.totient 1) := by
    simpa [Nat.totient_one, add_comm] using hP
  have hstep := ford_lemma_7_2 (x := x) (d := 1) (e := 54 * k) hx
    (one_dvd x) (by simp) (by simp [rad_one]) (by simpa using h54k) hP'
  simpa [Nat.totient_one, add_comm] using hstep

/-- **Klee's (1947) Three-Way Valuation Split**:
Every Carmichael counterexample falls into one of Klee's three cases on the 3-adic valuation:
`(3 ^ 2 ∥ x ∧ 13 ^ 2 ∣ x) ∨ (3 ^ 3 ∥ x ∧ 19 ^ 2 ∣ x) ∨ (81 ∣ x ∧ 19 ^ 2 ∣ x)`. -/
theorem klee_three_way_case_split {x : ℕ} (hx : IsCarmichaelCounterexample x) :
    (ExactPowDvd 3 2 x ∧ 13 ^ 2 ∣ x) ∨
      (ExactPowDvd 3 3 x ∧ 19 ^ 2 ∣ x) ∨
      (81 ∣ x ∧ 19 ^ 2 ∣ x) := by
  have h9 : 3 ^ 2 ∣ x := by simpa using nine_dvd_counterexample hx
  rcases exactPowDvd_or_succ_pow_dvd h9 with hex2 | h27
  · exact Or.inl ⟨hex2, thirteen_sq_dvd_case1 hx (by simpa using hex2.2)⟩
  · have h27' : 27 ∣ x := by simpa using h27
    rcases exactPowDvd_or_succ_pow_dvd h27 with hex3 | h81
    · exact Or.inr (Or.inl ⟨hex3, nineteen_sq_dvd_case2 hx h27'⟩)
    · exact Or.inr (Or.inr ⟨by simpa using h81, nineteen_sq_dvd_case2 hx h27'⟩)

/-! ## Part II: Ford's (1998, §7.3) Divisible-Preimage Question & `k = 10` Descent Tree -/

/-- `m` is a **divisible-by-`k` totient witness** (Ford 1998, §7.3, counted by `V(x; k)`) if `m`
is a totient (`∃ x > 0, φ(x) = m`) and every positive preimage `y` with `φ(y) = m` satisfies
`k ∣ y`. -/
def IsDivisibleTotientWitness (k m : ℕ) : Prop :=
  (∃ x : ℕ, 0 < x ∧ Nat.totient x = m) ∧
    ∀ y : ℕ, 0 < y → Nat.totient y = m → k ∣ y

/-- **Ford's (1998, §7.3) Reduction of Carmichael's Conjecture to `k = 6`**:
If no totient `m` has all of its positive preimages divisible by `6`, then no Carmichael
counterexample exists. -/
theorem no_k6_witness_implies_carmichael
    (h6 : ¬ ∃ m : ℕ, IsDivisibleTotientWitness 6 m) :
    ∀ x : ℕ, ¬ IsCarmichaelCounterexample x := by
  intro x hx
  apply h6
  refine ⟨Nat.totient x, ⟨x, hx.1, rfl⟩, ?_⟩
  intro y _ hy
  have hyx : y = x := hx.2 y hy
  subst hyx
  have h2 : 2 ∣ y := dvd_trans (by norm_num : 2 ∣ 4) (four_dvd_counterexample hx)
  have h3 : 3 ∣ y := dvd_trans (by norm_num : 3 ∣ 9) (nine_dvd_counterexample hx)
  have h6y := (by decide : Nat.Coprime 2 3).mul_dvd_of_dvd_of_dvd h2 h3
  norm_num at h6y
  exact h6y

/-- Helper: `φ(n)` is never an odd integer greater than `1`. -/
theorem not_totient_odd_gt_one {n m : ℕ} (hm_odd : Odd m) (hm_gt : 1 < m) :
    Nat.totient n ≠ m := by
  intro h
  by_cases hn3 : 3 ≤ n
  · have heven : Even (Nat.totient n) := totient_even_of_ge_three hn3
    rw [h] at heven
    exact (Nat.not_even_iff_odd.mpr hm_odd) heven
  · interval_cases n <;> simp [Nat.totient_zero, Nat.totient_one, Nat.totient_two] at h <;> omega

/-- **Ford's Concrete Witness for `k = 11`**: `m = 110` is a totient (`φ(121) = 110`) all of whose
positive preimages are divisible by `11` (`121` and `242`). -/
theorem k11_witness_110 : IsDivisibleTotientWitness 11 110 := by
  refine ⟨⟨121, by norm_num, by decide⟩, ?_⟩
  intro y hy_pos hy_tot
  have hy_ne : y ≠ 0 := Nat.ne_of_gt hy_pos
  have h11_tot : 11 ∣ Nat.totient y := by rw [hy_tot]; norm_num
  rcases (prime_dvd_totient_iff hy_ne (by norm_num : Nat.Prime 11)).mp h11_tot with
    hsq | ⟨q, hq_mem, h11_qm1⟩
  · exact dvd_trans (dvd_pow_self 11 (by norm_num : 2 ≠ 0)) hsq
  · exfalso
    have hqp : Nat.Prime q := Nat.prime_of_mem_primeFactors hq_mem
    have hq_dvd_y : q ∣ y := Nat.dvd_of_mem_primeFactors hq_mem
    have hqm1_dvd : q - 1 ∣ 110 := by
      rw [← hy_tot, ← Nat.totient_prime hqp]
      exact Nat.totient_dvd_of_dvd hq_dvd_y
    rcases h11_qm1 with ⟨j, hj⟩
    have hj_pos : 0 < j := by
      have hq2 := hqp.two_le
      by_contra h0
      have hj0 : j = 0 := by omega
      rw [hj0, mul_zero] at hj
      omega
    have hj_dvd : j ∣ 10 := by
      rw [hj] at hqm1_dvd
      rcases hqm1_dvd with ⟨t, ht⟩
      exact ⟨t, by linarith⟩
    have hj_cases : j = 1 ∨ j = 2 ∨ j = 5 ∨ j = 10 := by
      have hle : j ≤ 10 := Nat.le_of_dvd (by norm_num) hj_dvd
      interval_cases j <;> omega
    have hq_eq : q = 1 + 11 * j := by
      have hq2 := hqp.two_le
      omega
    rcases hj_cases with rfl | rfl | rfl | rfl
    · rw [hq_eq] at hqp; norm_num at hqp
    · have hq23 : q = 23 := by omega
      subst hq23
      have h23_sq : ¬ 23 ^ 2 ∣ y := by
        intro hsq23
        have hd := Nat.totient_dvd_of_dvd hsq23
        rw [Nat.totient_prime_pow (by norm_num : Nat.Prime 23) (by norm_num), hy_tot] at hd
        norm_num at hd
      have hcop23 : Nat.Coprime 23 (y / 23) := by
        rw [hqp.coprime_iff_not_dvd]
        rintro ⟨t, ht⟩
        apply h23_sq
        have hmul : 23 * (y / 23) = y := Nat.mul_div_cancel' hq_dvd_y
        exact ⟨t, by rw [← hmul, ht]; ring⟩
      have hmul_tot : Nat.totient 23 * Nat.totient (y / 23) = 110 := by
        rw [← Nat.totient_mul hcop23, Nat.mul_div_cancel' hq_dvd_y, hy_tot]
      have h22 : Nat.totient 23 = 22 := by decide
      rw [h22] at hmul_tot
      have htot5 : Nat.totient (y / 23) = 5 := by omega
      exact not_totient_odd_gt_one (by decide : Odd 5) (by norm_num) htot5
    · rw [hq_eq] at hqp; norm_num at hqp
    · rw [hq_eq] at hqp; norm_num at hqp

/-- **Ford's Concrete Witness for `k = 9` (and `k = 3`)**: `m = 54` is a totient (`φ(81) = 54`)
all of whose positive preimages (`81` and `162`) are divisible by `9`. -/
theorem k9_witness_54 : IsDivisibleTotientWitness 9 54 := by
  refine ⟨⟨81, by norm_num, by decide⟩, ?_⟩
  intro y hy_pos hy_tot
  have hy_ne : y ≠ 0 := Nat.ne_of_gt hy_pos
  have hno_ge5 : ∀ q ∈ y.primeFactors, q = 2 ∨ q = 3 := by
    intro q hq_mem
    have hqp : Nat.Prime q := Nat.prime_of_mem_primeFactors hq_mem
    have hq_dvd : q ∣ y := Nat.dvd_of_mem_primeFactors hq_mem
    have hqm1_dvd : q - 1 ∣ 54 := by
      rw [← hy_tot, ← Nat.totient_prime hqp]
      exact Nat.totient_dvd_of_dvd hq_dvd
    have hq_le : q ≤ 55 := by
      have := Nat.le_of_dvd (by norm_num) hqm1_dvd
      omega
    have hcases : q = 2 ∨ q = 3 ∨ q = 7 ∨ q = 19 := by
      have hq2 := hqp.two_le
      by_contra hbad
      interval_cases q <;> first | omega | (revert hqp hqm1_dvd; decide)
    rcases hcases with rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exfalso
      have h7_sq : ¬ 7 ^ 2 ∣ y := by
        intro hsq
        have hd := Nat.totient_dvd_of_dvd hsq
        rw [Nat.totient_prime_pow (by norm_num : Nat.Prime 7) (by norm_num), hy_tot] at hd
        norm_num at hd
      have hcop7 : Nat.Coprime 7 (y / 7) := by
        rw [hqp.coprime_iff_not_dvd]
        rintro ⟨t, ht⟩
        apply h7_sq
        have hmul : 7 * (y / 7) = y := Nat.mul_div_cancel' hq_dvd
        exact ⟨t, by rw [← hmul, ht]; ring⟩
      have hmul_tot : Nat.totient 7 * Nat.totient (y / 7) = 54 := by
        rw [← Nat.totient_mul hcop7, Nat.mul_div_cancel' hq_dvd, hy_tot]
      have h6 : Nat.totient 7 = 6 := by decide
      rw [h6] at hmul_tot
      have htot9 : Nat.totient (y / 7) = 9 := by omega
      exact not_totient_odd_gt_one (by decide : Odd 9) (by norm_num) htot9
    · exfalso
      have h19_sq : ¬ 19 ^ 2 ∣ y := by
        intro hsq
        have hd := Nat.totient_dvd_of_dvd hsq
        rw [Nat.totient_prime_pow (by norm_num : Nat.Prime 19) (by norm_num), hy_tot] at hd
        norm_num at hd
      have hcop19 : Nat.Coprime 19 (y / 19) := by
        rw [hqp.coprime_iff_not_dvd]
        rintro ⟨t, ht⟩
        apply h19_sq
        have hmul : 19 * (y / 19) = y := Nat.mul_div_cancel' hq_dvd
        exact ⟨t, by rw [← hmul, ht]; ring⟩
      have hmul_tot : Nat.totient 19 * Nat.totient (y / 19) = 54 := by
        rw [← Nat.totient_mul hcop19, Nat.mul_div_cancel' hq_dvd, hy_tot]
      have h18 : Nat.totient 19 = 18 := by decide
      rw [h18] at hmul_tot
      have htot3 : Nat.totient (y / 19) = 3 := by omega
      exact not_totient_odd_gt_one (by decide : Odd 3) (by norm_num) htot3
  have hfac3 : (Nat.totient y).factorization 3 = 3 := by
    rw [hy_tot]
    have h54 : (54 : ℕ) = 2 * 3 ^ 3 := by norm_num
    rw [h54, Nat.factorization_mul (by norm_num) (by norm_num), Finsupp.add_apply,
      Nat.prime_two.factorization, Finsupp.single_eq_of_ne (by omega), zero_add,
      Nat.factorization_pow, Finsupp.smul_apply, Nat.prime_three.factorization_self]
    rfl
  rw [totient_factorization_eq hy_ne Nat.prime_three] at hfac3
  have hsum0 : ∑ q ∈ y.primeFactors.erase 3, (q - 1).factorization 3 = 0 := by
    refine Finset.sum_eq_zero fun q hq => ?_
    have hq_ne : q ≠ 3 := Finset.ne_of_mem_erase hq
    rcases hno_ge5 q (Finset.mem_of_mem_erase hq) with rfl | rfl
    · simp
    · exact False.elim (hq_ne rfl)
  rw [hsum0, add_zero] at hfac3
  have hfy : y.factorization 3 = 4 := by omega
  have h81 : 3 ^ 4 ∣ y := by
    rw [← hfy]
    exact Nat.ordProj_dvd y 3
  exact dvd_trans (by norm_num : 9 ∣ 3 ^ 4) h81

/-- `m = 54` is also a witness for `k = 3`. -/
theorem k3_witness_54 : IsDivisibleTotientWitness 3 54 :=
  ⟨k9_witness_54.1, fun y hy htot => dvd_trans (by norm_num : 3 ∣ 9) (k9_witness_54.2 y hy htot)⟩

/-! ### `k = 10` Structural Reduction, Lemmas A, B, B2, C, and Proposition 3 -/

/-- **Proposition 1 (`t3-1.md`)**: `m` is a `k = 10` witness iff `m` is a totient with no odd
positive preimage and no positive preimage coprime to `5`. -/
theorem k10_witness_iff (m : ℕ) :
    IsDivisibleTotientWitness 10 m ↔
      (∃ x : ℕ, 0 < x ∧ Nat.totient x = m) ∧
        (∀ y : ℕ, 0 < y → Nat.totient y = m → 2 ∣ y ∧ 5 ∣ y) := by
  unfold IsDivisibleTotientWitness
  refine and_congr_right fun _ => forall_congr' fun y => imp_congr_right fun _ =>
    imp_congr_right fun _ => ?_
  constructor
  · intro h10
    exact ⟨dvd_trans (by norm_num : 2 ∣ 10) h10, dvd_trans (by norm_num : 5 ∣ 10) h10⟩
  · rintro ⟨h2, h5⟩
    have := (by decide : Nat.Coprime 2 5).mul_dvd_of_dvd_of_dvd h2 h5
    norm_num at this
    exact this

/-- **Lemma A (`t3-1.md`)**: Every positive preimage `x` of a `k = 10` witness `m` satisfies
`4 ∣ x`, `25 ∣ x`, `100 ∣ x`, and `40 ∣ m`. -/
theorem k10_lemma_A {m x : ℕ}
    (hm : IsDivisibleTotientWitness 10 m)
    (hx_pos : 0 < x)
    (hx_tot : Nat.totient x = m) :
    4 ∣ x ∧ 25 ∣ x ∧ 100 ∣ x ∧ 40 ∣ m := by
  have ⟨h2x, h5x⟩ := ((k10_witness_iff m).mp hm).2 x hx_pos hx_tot
  have h4 : 4 ∣ x := by
    rcases h2x with ⟨y, rfl⟩
    have hy_pos : 0 < y := by omega
    by_cases hy_even : 2 ∣ y
    · rcases hy_even with ⟨z, rfl⟩
      exact ⟨z, by ring⟩
    · exfalso
      have hy_odd : Odd y := Nat.odd_iff.mpr (by omega)
      have hy_tot : Nat.totient y = m := by
        rw [← hx_tot, totient_two_mul_odd hy_odd]
      have ⟨h2y, _⟩ := ((k10_witness_iff m).mp hm).2 y hy_pos hy_tot
      rcases h2y with ⟨z, rfl⟩
      rcases hy_odd with ⟨u, hu⟩
      omega
  have h25 : 25 ∣ x := by
    by_contra hnot25
    have hex5 : ExactPowDvd 5 1 x := ⟨by simpa using h5x, by simpa using hnot25⟩
    have hcop5 : Nat.Coprime 5 (x / 5) := by
      simpa using coprime_div_of_exactPowDvd (by norm_num : Nat.Prime 5) hex5
    set w := x / 5
    have h5w : 5 * w = x := Nat.mul_div_cancel' h5x
    have hw_pos : 0 < w := Nat.pos_of_ne_zero fun h0 => by
      rw [h0, mul_zero] at h5w
      omega
    have h2w : 2 ∣ w := by
      have h4_5w : 4 ∣ 5 * w := h5w.symm ▸ h4
      have h4w : 4 ∣ w := (by decide : Nat.Coprime 4 5).dvd_of_dvd_mul_left h4_5w
      exact dvd_trans (by norm_num : 2 ∣ 4) h4w
    let x' := w * 4
    have hx'_pos : 0 < x' := by dsimp [x']; omega
    have hx'_tot : Nat.totient x' = m := by
      have hpr4 : ∀ q : ℕ, Nat.Prime q → q ∣ 4 → q ∣ w := by
        intro q hq hq4
        have hq2 : q = 2 := by
          have : 4 = 2 ^ 2 := by norm_num
          rw [this] at hq4
          exact (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp (hq.dvd_of_dvd_pow hq4)
        rwa [hq2]
      calc
        Nat.totient (w * 4) = Nat.totient w * 4 := totient_mul_of_primes_dvd 4 w hpr4
        _ = Nat.totient 5 * Nat.totient w := by
          have : Nat.totient 5 = 4 := by decide
          rw [this]; ring
        _ = Nat.totient (5 * w) := (Nat.totient_mul hcop5).symm
        _ = m := by rw [h5w, hx_tot]
    have ⟨_, h5x'⟩ := ((k10_witness_iff m).mp hm).2 x' hx'_pos hx'_tot
    have hcop5_x' : Nat.Coprime 5 (w * 4) :=
      hcop5.mul_right (by decide : Nat.Coprime 5 4)
    exact (by norm_num : ¬ (5 ∣ 1)) (hcop5_x'.gcd_eq_one ▸ Nat.dvd_gcd dvd_rfl h5x')
  have h100 : 100 ∣ x := by
    have := (by decide : Nat.Coprime 4 25).mul_dvd_of_dvd_of_dvd h4 h25
    norm_num at this
    exact this
  have h40 : 40 ∣ m := by
    have hd := Nat.totient_dvd_of_dvd h100
    have htot100 : Nat.totient 100 = 40 := by decide
    rwa [htot100, hx_tot] at hd
  exact ⟨h4, h25, h100, h40⟩

/-- **Lemma C for Prime `5` (`t3-descent-1.md`, §1)**:
Let `x > 0` be a preimage of a `k = 10` witness `m`. Suppose `d ∣ x`, `gcd(d, x/d) = 1`, `5 ∣ d`,
`e ∣ (x/d) / rad(x/d)`, `(¬ 2 ∣ d ∨ t = 0)`, and `(∏_{P ∈ S} (P - 1)) * 2 ^ t = e * φ(d)` for a
finite set `S` of primes none equal to `5` (note: `S` may even be empty when `e * φ(d) = 2 ^ t`,
producing an immediate contradiction!). Then `∃ P ∈ S, P ∣ x`. -/
theorem k10_lemma_C_five {m x d e t : ℕ} {S : Finset ℕ}
    (hm : IsDivisibleTotientWitness 10 m)
    (hx_pos : 0 < x)
    (hx_tot : Nat.totient x = m)
    (hd : d ∣ x)
    (hcop : Nat.Coprime d (x / d))
    (h5d : 5 ∣ d)
    (he : e ∣ (x / d) / rad (x / d))
    (hguard : ¬ (2 ∣ d) ∨ t = 0)
    (hS_prime : ∀ P ∈ S, Nat.Prime P ∧ P ≠ 5)
    (hprod : (∏ P ∈ S, (P - 1)) * 2 ^ t = e * Nat.totient d) :
    ∃ P ∈ S, P ∣ x := by
  by_contra hall
  push Not at hall
  obtain ⟨h4x, _, _, _⟩ := k10_lemma_A hm hx_pos hx_tot
  -- First note 2 ∉ S since 2 ∣ 4 ∣ x.
  have hS_odd : ∀ P ∈ S, P ≠ 2 := by
    intro P hP rfl
    exact hall 2 hP (dvd_trans (by norm_num : 2 ∣ 4) h4x)
  set w := x / d
  have hdw : d * w = x := Nat.mul_div_cancel' hd
  have hw_pos : 0 < w := Nat.pos_of_ne_zero fun h0 => by
    rw [h0, mul_zero] at hdw
    omega
  obtain ⟨hedvd, _, htot_w⟩ := totient_div_of_dvd_div_rad hw_pos he
  have hwe_pos : 0 < w / e := Nat.div_pos (Nat.le_of_dvd hw_pos hedvd)
    (Nat.pos_of_dvd_of_pos hedvd hw_pos)
  have hwe_dvd_x : w / e ∣ x := dvd_trans (Nat.div_dvd_of_dvd hedvd) (hdw ▸ dvd_mul_left w d)
  -- Check (w / e) * 2 ^ t has totient φ(w / e) * 2 ^ t:
  have h2t_tot : Nat.totient ((w / e) * 2 ^ t) = Nat.totient (w / e) * 2 ^ t := by
    rcases hguard with h2ndvd_d | rfl
    · have h2d_cop : Nat.Coprime 4 d := by
        have hcop2d : Nat.Coprime 2 d := Nat.prime_two.coprime_iff_not_dvd.mpr h2ndvd_d
        have : (4 : ℕ) = 2 ^ 2 := by norm_num
        rw [this]
        exact hcop2d.pow_left 2
      have h4w : 4 ∣ w := h2d_cop.dvd_of_dvd_mul_left (hdw.symm ▸ h4x)
      have h2w : 2 ∣ w := dvd_trans (by norm_num : 2 ∣ 4) h4w
      have h2_mem : 2 ∈ w.primeFactors :=
        Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2w, Nat.ne_of_gt hw_pos⟩
      have h2_rad : 2 ∣ rad w := dvd_rad_of_mem_primeFactors h2_mem
      have hrad_dvd_we : rad w ∣ w / e := by
        rcases he with ⟨u, hu⟩
        have hw_eq : w = e * (u * rad w) := by
          calc
            w = w / rad w * rad w := (Nat.div_mul_cancel (rad_dvd_self w)).symm
            _ = (e * u) * rad w := by rw [hu]
            _ = e * (u * rad w) := by ring
        have he_pos : 0 < e := Nat.pos_of_dvd_of_pos hedvd hw_pos
        have hwe_eq : w / e = u * rad w := by
          conv_lhs => rw [hw_eq]
          exact Nat.mul_div_cancel_left _ he_pos
        rw [hwe_eq]
        exact dvd_mul_left (rad w) u
      have h2_we : 2 ∣ w / e := dvd_trans h2_rad hrad_dvd_we
      apply totient_mul_of_primes_dvd
      intro q hq hq2t
      have hq2 : q = 2 := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp (hq.dvd_of_dvd_pow hq2t)
      rwa [hq2]
    · simp
  let x' := (∏ P ∈ S, P) * ((w / e) * 2 ^ t)
  have hx'_pos : 0 < x' := mul_pos
    (Finset.prod_pos fun P hP => (hS_prime P hP).1.pos)
    (mul_pos hwe_pos (pow_pos (by norm_num) t))
  have hcop_S_rhs : Nat.Coprime (∏ P ∈ S, P) ((w / e) * 2 ^ t) := by
    refine Nat.Coprime.prod_left fun P hP => ?_
    have hPp : Nat.Prime P := (hS_prime P hP).1
    have hcop_we : Nat.Coprime P (w / e) :=
      hPp.coprime_iff_not_dvd.mpr fun h => hall P hP (dvd_trans h hwe_dvd_x)
    have hcop_2t : Nat.Coprime P (2 ^ t) :=
      ((Nat.coprime_primes hPp Nat.prime_two).mpr (hS_odd P hP)).pow_right t
    exact hcop_we.mul_right hcop_2t
  have hx'_tot : Nat.totient x' = m := by
    calc
      Nat.totient x' = Nat.totient (∏ P ∈ S, P) * Nat.totient ((w / e) * 2 ^ t) :=
        Nat.totient_mul hcop_S_rhs
      _ = (∏ P ∈ S, (P - 1)) * (Nat.totient (w / e) * 2 ^ t) := by
        rw [totient_prod_primes (fun P hP => (hS_prime P hP).1), h2t_tot]
      _ = ((∏ P ∈ S, (P - 1)) * 2 ^ t) * Nat.totient (w / e) := by ring
      _ = (e * Nat.totient d) * Nat.totient (w / e) := by rw [hprod]
      _ = Nat.totient d * (Nat.totient (w / e) * e) := by ring
      _ = Nat.totient d * Nat.totient w := by rw [htot_w]
      _ = Nat.totient (d * w) := (Nat.totient_mul hcop).symm
      _ = m := by rw [hdw, hx_tot]
  have ⟨_, h5x'⟩ := ((k10_witness_iff m).mp hm).2 x' hx'_pos hx'_tot
  -- Yet 5 is coprime to x'!
  have hcop5_x' : Nat.Coprime 5 x' := by
    have hcop5_S : Nat.Coprime 5 (∏ P ∈ S, P) := by
      refine Nat.Coprime.prod_right fun P hP => ?_
      exact (Nat.coprime_primes (by norm_num) (hS_prime P hP).1).mpr (Ne.symm (hS_prime P hP).2)
    have hcop5_w : Nat.Coprime 5 w := hcop.coprime_dvd_left h5d
    have hcop5_we : Nat.Coprime 5 (w / e) := hcop5_w.coprime_dvd_right (Nat.div_dvd_of_dvd hedvd)
    have hcop5_2t : Nat.Coprime 5 (2 ^ t) := (by decide : Nat.Coprime 5 2).pow_right t
    exact hcop5_S.mul_right (hcop5_we.mul_right hcop5_2t)
  exact (by norm_num : ¬ (5 ∣ 1)) (hcop5_x'.gcd_eq_one ▸ Nat.dvd_gcd dvd_rfl h5x')

/-- **Lemma C for Prime `2` (`t3-descent-1.md`, §1)**:
Let `x > 0` be a preimage of a `k = 10` witness `m`. Suppose `d ∣ x`, `gcd(d, x/d) = 1`, `2 ∣ d`,
`e ∣ (x/d) / rad(x/d)`, `(¬ 5 ∣ d ∨ t = 0)`, and `(∏_{P ∈ S} (P - 1)) * 5 ^ t = e * φ(d)` for a
finite set `S` of odd primes (`P ≠ 2`). Then `∃ P ∈ S, P ∣ x`. -/
theorem k10_lemma_C_two {m x d e t : ℕ} {S : Finset ℕ}
    (hm : IsDivisibleTotientWitness 10 m)
    (hx_pos : 0 < x)
    (hx_tot : Nat.totient x = m)
    (hd : d ∣ x)
    (hcop : Nat.Coprime d (x / d))
    (h2d : 2 ∣ d)
    (he : e ∣ (x / d) / rad (x / d))
    (hguard : ¬ (5 ∣ d) ∨ t = 0)
    (hS_prime : ∀ P ∈ S, Nat.Prime P ∧ P ≠ 2)
    (hprod : (∏ P ∈ S, (P - 1)) * 5 ^ t = e * Nat.totient d) :
    ∃ P ∈ S, P ∣ x := by
  by_contra hall
  push Not at hall
  obtain ⟨_, h25x, _, _⟩ := k10_lemma_A hm hx_pos hx_tot
  set w := x / d
  have hdw : d * w = x := Nat.mul_div_cancel' hd
  have hw_pos : 0 < w := Nat.pos_of_ne_zero fun h0 => by
    rw [h0, mul_zero] at hdw
    omega
  obtain ⟨hedvd, _, htot_w⟩ := totient_div_of_dvd_div_rad hw_pos he
  have hwe_pos : 0 < w / e := Nat.div_pos (Nat.le_of_dvd hw_pos hedvd)
    (Nat.pos_of_dvd_of_pos hedvd hw_pos)
  have hwe_dvd_x : w / e ∣ x := dvd_trans (Nat.div_dvd_of_dvd hedvd) (hdw ▸ dvd_mul_left w d)
  have h5t_tot : Nat.totient ((w / e) * 5 ^ t) = Nat.totient (w / e) * 5 ^ t := by
    rcases hguard with h5ndvd_d | rfl
    · have h25d_cop : Nat.Coprime 25 d := by
        have hcop5d : Nat.Coprime 5 d :=
          (by norm_num : Nat.Prime 5).coprime_iff_not_dvd.mpr h5ndvd_d
        have : (25 : ℕ) = 5 ^ 2 := by norm_num
        rw [this]
        exact hcop5d.pow_left 2
      have h25w : 25 ∣ w := h25d_cop.dvd_of_dvd_mul_left (hdw.symm ▸ h25x)
      have h5w : 5 ∣ w := dvd_trans (by norm_num : 5 ∣ 25) h25w
      have h5_mem : 5 ∈ w.primeFactors :=
        Nat.mem_primeFactors.mpr ⟨by norm_num, h5w, Nat.ne_of_gt hw_pos⟩
      have h5_rad : 5 ∣ rad w := dvd_rad_of_mem_primeFactors h5_mem
      have hrad_dvd_we : rad w ∣ w / e := by
        rcases he with ⟨u, hu⟩
        have hw_eq : w = e * (u * rad w) := by
          calc
            w = w / rad w * rad w := (Nat.div_mul_cancel (rad_dvd_self w)).symm
            _ = (e * u) * rad w := by rw [hu]
            _ = e * (u * rad w) := by ring
        have he_pos : 0 < e := Nat.pos_of_dvd_of_pos hedvd hw_pos
        have hwe_eq : w / e = u * rad w := by
          conv_lhs => rw [hw_eq]
          exact Nat.mul_div_cancel_left _ he_pos
        rw [hwe_eq]
        exact dvd_mul_left (rad w) u
      have h5_we : 5 ∣ w / e := dvd_trans h5_rad hrad_dvd_we
      apply totient_mul_of_primes_dvd
      intro q hq hq5t
      have hq5 : q = 5 :=
        (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hq5t)
      rwa [hq5]
    · simp
  let x' := (∏ P ∈ S, P) * ((w / e) * 5 ^ t)
  have hx'_pos : 0 < x' := mul_pos
    (Finset.prod_pos fun P hP => (hS_prime P hP).1.pos)
    (mul_pos hwe_pos (pow_pos (by norm_num) t))
  have hcop_S_rhs : Nat.Coprime (∏ P ∈ S, P) ((w / e) * 5 ^ t) := by
    refine Nat.Coprime.prod_left fun P hP => ?_
    have hPp : Nat.Prime P := (hS_prime P hP).1
    have hcop_we : Nat.Coprime P (w / e) :=
      hPp.coprime_iff_not_dvd.mpr fun h => hall P hP (dvd_trans h hwe_dvd_x)
    have hcop_5t : Nat.Coprime P (5 ^ t) := by
      by_cases hP5 : P = 5
      · subst hP5
        -- Note if 5 ∈ S, 5 ∣ x, contradicting hall 5 hP!
        exact False.elim (hall 5 hP (dvd_trans (by norm_num : 5 ∣ 25) h25x))
      · exact ((Nat.coprime_primes hPp (by norm_num)).mpr hP5).pow_right t
    exact hcop_we.mul_right hcop_5t
  have hx'_tot : Nat.totient x' = m := by
    calc
      Nat.totient x' = Nat.totient (∏ P ∈ S, P) * Nat.totient ((w / e) * 5 ^ t) :=
        Nat.totient_mul hcop_S_rhs
      _ = (∏ P ∈ S, (P - 1)) * (Nat.totient (w / e) * 5 ^ t) := by
        rw [totient_prod_primes (fun P hP => (hS_prime P hP).1), h5t_tot]
      _ = ((∏ P ∈ S, (P - 1)) * 5 ^ t) * Nat.totient (w / e) := by ring
      _ = (e * Nat.totient d) * Nat.totient (w / e) := by rw [hprod]
      _ = Nat.totient d * (Nat.totient (w / e) * e) := by ring
      _ = Nat.totient d * Nat.totient w := by rw [htot_w]
      _ = Nat.totient (d * w) := (Nat.totient_mul hcop).symm
      _ = m := by rw [hdw, hx_tot]
  have ⟨h2x', _⟩ := ((k10_witness_iff m).mp hm).2 x' hx'_pos hx'_tot
  have hcop2_x' : Nat.Coprime 2 x' := by
    have hcop2_S : Nat.Coprime 2 (∏ P ∈ S, P) := by
      refine Nat.Coprime.prod_right fun P hP => ?_
      exact (Nat.coprime_primes Nat.prime_two (hS_prime P hP).1).mpr (Ne.symm (hS_prime P hP).2)
    have hcop2_w : Nat.Coprime 2 w := hcop.coprime_dvd_left h2d
    have hcop2_we : Nat.Coprime 2 (w / e) := hcop2_w.coprime_dvd_right (Nat.div_dvd_of_dvd hedvd)
    have hcop2_5t : Nat.Coprime 2 (5 ^ t) := (by decide : Nat.Coprime 2 5).pow_right t
    exact hcop2_S.mul_right (hcop2_we.mul_right hcop2_5t)
  exact (by norm_num : ¬ (2 ∣ 1)) (hcop2_x'.gcd_eq_one ▸ Nat.dvd_gcd dvd_rfl h2x')

/-- **Lemma B (`t3-1.md`, repaired `F17-A`)**: Prime-5 single-prime forcing rule (`S = {P}`).
Note: `rad(φ(d)) ∣ x` is kept in `t3-1.md` for uniform tracking of `P - 1`'s primes in the tree,
while `P ∣ x` itself already follows from `(P - 1) * 2 ^ t = e * φ(d)` and `(¬ 2 ∣ d ∨ t = 0)`. -/
theorem k10_lemma_B {m x d e t P : ℕ}
    (hm : IsDivisibleTotientWitness 10 m)
    (hx_pos : 0 < x)
    (hx_tot : Nat.totient x = m)
    (hd : d ∣ x)
    (hcop : Nat.Coprime d (x / d))
    (h5d : 5 ∣ d)
    (he : e ∣ (x / d) / rad (x / d))
    (hguard : ¬ (2 ∣ d) ∨ t = 0)
    (hP : Nat.Prime P)
    (hprod : (P - 1) * 2 ^ t = e * Nat.totient d) :
    P ∣ x := by
  by_cases hP5 : P = 5
  · subst hP5
    exact dvd_trans h5d hd
  · obtain ⟨Q, hQmem, hQdvd⟩ :=
      k10_lemma_C_five (S := {P}) hm hx_pos hx_tot hd hcop h5d he hguard
        (fun Q hQ => ⟨(Finset.mem_singleton.mp hQ) ▸ hP, (Finset.mem_singleton.mp hQ) ▸ hP5⟩)
        (by simpa using hprod)
    rwa [Finset.mem_singleton.mp hQmem] at hQdvd

/-- **Lemma B2 (`t3-1.md`, repaired `F17-A`)**: Prime-2 single-prime forcing rule (`S = {P}`). -/
theorem k10_lemma_B2 {m x d e t P : ℕ}
    (hm : IsDivisibleTotientWitness 10 m)
    (hx_pos : 0 < x)
    (hx_tot : Nat.totient x = m)
    (hd : d ∣ x)
    (hcop : Nat.Coprime d (x / d))
    (h2d : 2 ∣ d)
    (he : e ∣ (x / d) / rad (x / d))
    (hguard : ¬ (5 ∣ d) ∨ t = 0)
    (hP : Nat.Prime P)
    (hprod : (P - 1) * 5 ^ t = e * Nat.totient d) :
    P ∣ x := by
  by_cases hP2 : P = 2
  · subst hP2
    exact dvd_trans h2d hd
  · obtain ⟨Q, hQmem, hQdvd⟩ :=
      k10_lemma_C_two (S := {P}) hm hx_pos hx_tot hd hcop h2d he hguard
        (fun Q hQ => ⟨(Finset.mem_singleton.mp hQ) ▸ hP, (Finset.mem_singleton.mp hQ) ▸ hP2⟩)
        (by simpa using hprod)
    rwa [Finset.mem_singleton.mp hQmem] at hQdvd

/-- Helper: Round-1 prime-5 forcing from `ExactPowDvd 5 b x` (`2 ≤ b`) and `2 ^ a ∣ x` (`2 ≤ a`). -/
theorem k10_round1_five_force {m x a b i t P : ℕ}
    (hm : IsDivisibleTotientWitness 10 m)
    (hx_pos : 0 < x)
    (hx_tot : Nat.totient x = m)
    (ha : 2 ^ a ∣ x)
    (hb : ExactPowDvd 5 b x)
    (hb_ge2 : 2 ≤ b)
    (hi : i + 1 ≤ a)
    (hP : Nat.Prime P)
    (hprod : (P - 1) * 2 ^ t = 2 ^ i * (4 * 5 ^ (b - 1))) :
    P ∣ x := by
  have hcop5 : Nat.Coprime (5 ^ b) (x / 5 ^ b) :=
    coprime_div_of_exactPowDvd (by norm_num) hb
  have h5_dvd_5b : 5 ∣ 5 ^ b := dvd_pow_self 5 (by omega)
  have h2_ndvd_5b : ¬ (2 ∣ 5 ^ b) := by
    intro h
    have := Nat.Prime.dvd_of_dvd_pow Nat.prime_two h
    norm_num at this
  set w := x / 5 ^ b
  have hdw : 5 ^ b * w = x := Nat.mul_div_cancel' hb.1
  have hw_pos : 0 < w := Nat.pos_of_ne_zero fun h0 => by
    rw [h0, mul_zero] at hdw
    omega
  have h2a_w : 2 ^ a ∣ w := by
    have hcop_2a_5b : Nat.Coprime (2 ^ a) (5 ^ b) :=
      ((by decide : Nat.Coprime 2 5).pow_left a).pow_right b
    exact hcop_2a_5b.dvd_of_dvd_mul_left (hdw.symm ▸ ha)
  have h2i1_w : 2 ^ (i + 1) ∣ w := dvd_trans (Nat.pow_dvd_pow 2 hi) h2a_w
  have he : 2 ^ i ∣ w / rad w := prime_pow_dvd_div_rad hw_pos Nat.prime_two h2i1_w
  have htot_5b : Nat.totient (5 ^ b) = 4 * 5 ^ (b - 1) := by
    rw [Nat.totient_prime_pow (by norm_num : Nat.Prime 5) (by omega)]
    ring
  exact k10_lemma_B hm hx_pos hx_tot hb.1 hcop5 h5_dvd_5b he (Or.inl h2_ndvd_5b) hP
    (htot_5b ▸ hprod)

/-- Helper: Round-1 prime-2 forcing from `ExactPowDvd 2 a x` (`2 ≤ a`) and `5 ^ b ∣ x` (`2 ≤ b`). -/
theorem k10_round1_two_force {m x a b j t P : ℕ}
    (hm : IsDivisibleTotientWitness 10 m)
    (hx_pos : 0 < x)
    (hx_tot : Nat.totient x = m)
    (ha : ExactPowDvd 2 a x)
    (ha_ge2 : 2 ≤ a)
    (hb : 5 ^ b ∣ x)
    (hj : j + 1 ≤ b)
    (hP : Nat.Prime P)
    (hprod : (P - 1) * 5 ^ t = 5 ^ j * 2 ^ (a - 1)) :
    P ∣ x := by
  have hcop2 : Nat.Coprime (2 ^ a) (x / 2 ^ a) :=
    coprime_div_of_exactPowDvd Nat.prime_two ha
  have h2_dvd_2a : 2 ∣ 2 ^ a := dvd_pow_self 2 (by omega)
  have h5_ndvd_2a : ¬ (5 ∣ 2 ^ a) := by
    intro h
    have := Nat.Prime.dvd_of_dvd_pow (by norm_num : Nat.Prime 5) h
    norm_num at this
  set w := x / 2 ^ a
  have hdw : 2 ^ a * w = x := Nat.mul_div_cancel' ha.1
  have hw_pos : 0 < w := Nat.pos_of_ne_zero fun h0 => by
    rw [h0, mul_zero] at hdw
    omega
  have h5b_w : 5 ^ b ∣ w := by
    have hcop_5b_2a : Nat.Coprime (5 ^ b) (2 ^ a) :=
      ((by decide : Nat.Coprime 5 2).pow_left b).pow_right a
    exact hcop_5b_2a.dvd_of_dvd_mul_left (hdw.symm ▸ hb)
  have h5j1_w : 5 ^ (j + 1) ∣ w := dvd_trans (Nat.pow_dvd_pow 5 hj) h5b_w
  have he : 5 ^ j ∣ w / rad w := prime_pow_dvd_div_rad hw_pos (by norm_num) h5j1_w
  have htot_2a : Nat.totient (2 ^ a) = 2 ^ (a - 1) := by
    rw [Nat.totient_prime_pow Nat.prime_two (by omega)]
    simp
  exact k10_lemma_B2 hm hx_pos hx_tot ha.1 hcop2 h2_dvd_2a he (Or.inl h5_ndvd_2a) hP
    (htot_2a ▸ hprod)

private theorem k10_totient_bound2 {m x e2 e5 : ℕ}
    (hm_pos : 0 < m) (hx_tot : Nat.totient x = m)
    (he2 : 1 ≤ e2) (he5 : 1 ≤ e5) (hd2 : 2 ^ e2 ∣ x) (hd5 : 5 ^ e5 ∣ x) :
    2 ^ (e2 - 1) * (5 ^ (e5 - 1) * 4) ≤ m := by
  have hcop : Nat.Coprime (2 ^ e2) (5 ^ e5) :=
    ((by decide : Nat.Coprime 2 5).pow_left e2).pow_right e5
  have hmul : 2 ^ e2 * 5 ^ e5 ∣ x := hcop.mul_dvd_of_dvd_of_dvd hd2 hd5
  have htot : Nat.totient (2 ^ e2 * 5 ^ e5) = 2 ^ (e2 - 1) * (5 ^ (e5 - 1) * 4) := by
    rw [Nat.totient_mul hcop, Nat.totient_prime_pow Nat.prime_two he2,
      Nat.totient_prime_pow (by norm_num) he5]
    ring
  exact htot ▸ Nat.le_of_dvd hm_pos (hx_tot ▸ Nat.totient_dvd_of_dvd hmul)

private theorem k10_totient_bound3 {m x e2 e5 p : ℕ}
    (hm_pos : 0 < m) (hx_tot : Nat.totient x = m)
    (he2 : 1 ≤ e2) (he5 : 1 ≤ e5) (hp : Nat.Prime p) (hp3 : 3 ≤ p) (hp5 : p ≠ 5)
    (hd2 : 2 ^ e2 ∣ x) (hd5 : 5 ^ e5 ∣ x) (hdp : p ∣ x) :
    2 ^ (e2 - 1) * (5 ^ (e5 - 1) * 4) * (p - 1) ≤ m := by
  have hcop25 : Nat.Coprime (2 ^ e2) (5 ^ e5) :=
    ((by decide : Nat.Coprime 2 5).pow_left e2).pow_right e5
  have hcop_p : Nat.Coprime (2 ^ e2 * 5 ^ e5) p := by
    have hc2 : Nat.Coprime 2 p := (Nat.coprime_primes Nat.prime_two hp).mpr (by omega)
    have hc5 : Nat.Coprime 5 p := (Nat.coprime_primes (by norm_num) hp).mpr (Ne.symm hp5)
    exact (hc2.pow_left e2).mul_left (hc5.pow_left e5)
  have hmul : 2 ^ e2 * 5 ^ e5 * p ∣ x :=
    hcop_p.mul_dvd_of_dvd_of_dvd (hcop25.mul_dvd_of_dvd_of_dvd hd2 hd5) hdp
  have htot : Nat.totient (2 ^ e2 * 5 ^ e5 * p) =
      2 ^ (e2 - 1) * (5 ^ (e5 - 1) * 4) * (p - 1) := by
    rw [Nat.totient_mul hcop_p, Nat.totient_mul hcop25,
      Nat.totient_prime_pow Nat.prime_two he2,
      Nat.totient_prime_pow (by norm_num) he5, Nat.totient_prime hp]
    ring
  exact htot ▸ Nat.le_of_dvd hm_pos (hx_tot ▸ Nat.totient_dvd_of_dvd hmul)

private theorem k10_totient_bound4 {m x e2 e5 p q : ℕ}
    (hm_pos : 0 < m) (hx_tot : Nat.totient x = m)
    (he2 : 1 ≤ e2) (he5 : 1 ≤ e5) (hp : Nat.Prime p) (hq : Nat.Prime q)
    (hp3 : 3 ≤ p) (hq3 : 3 ≤ q) (hp5 : p ≠ 5) (hq5 : q ≠ 5) (hpq : p ≠ q)
    (hd2 : 2 ^ e2 ∣ x) (hd5 : 5 ^ e5 ∣ x) (hdp : p ∣ x) (hdq : q ∣ x) :
    2 ^ (e2 - 1) * (5 ^ (e5 - 1) * 4) * (p - 1) * (q - 1) ≤ m := by
  have hcop25 : Nat.Coprime (2 ^ e2) (5 ^ e5) :=
    ((by decide : Nat.Coprime 2 5).pow_left e2).pow_right e5
  have hcop_p : Nat.Coprime (2 ^ e2 * 5 ^ e5) p :=
    (((Nat.coprime_primes Nat.prime_two hp).mpr (by omega)).pow_left e2).mul_left
      (((Nat.coprime_primes (by norm_num) hp).mpr (Ne.symm hp5)).pow_left e5)
  have hcop_q : Nat.Coprime (2 ^ e2 * 5 ^ e5 * p) q :=
    ((((Nat.coprime_primes Nat.prime_two hq).mpr (by omega)).pow_left e2).mul_left
      (((Nat.coprime_primes (by norm_num) hq).mpr (Ne.symm hq5)).pow_left e5)).mul_left
      ((Nat.coprime_primes hp hq).mpr hpq)
  have hmul : 2 ^ e2 * 5 ^ e5 * p * q ∣ x :=
    hcop_q.mul_dvd_of_dvd_of_dvd
      (hcop_p.mul_dvd_of_dvd_of_dvd (hcop25.mul_dvd_of_dvd_of_dvd hd2 hd5) hdp) hdq
  have htot : Nat.totient (2 ^ e2 * 5 ^ e5 * p * q) =
      2 ^ (e2 - 1) * (5 ^ (e5 - 1) * 4) * (p - 1) * (q - 1) := by
    rw [Nat.totient_mul hcop_q, Nat.totient_mul hcop_p, Nat.totient_mul hcop25,
      Nat.totient_prime_pow Nat.prime_two he2, Nat.totient_prime_pow (by norm_num) he5,
      Nat.totient_prime hp, Nat.totient_prime hq]
    ring
  exact htot ▸ Nat.le_of_dvd hm_pos (hx_tot ▸ Nat.totient_dvd_of_dvd hmul)

/-- **Proposition 3 (`t3-forcing-1.md`)**: Every `k = 10` witness satisfies `32000 ≤ m`
unconditionally from Round 1 forcing alone. -/
theorem k10_witness_ge_32000 {m : ℕ} (hm : IsDivisibleTotientWitness 10 m) :
    32000 ≤ m := by
  rcases hm.1 with ⟨x, hx_pos, hx_tot⟩
  obtain ⟨h4x, h25x, _, _⟩ := k10_lemma_A hm hx_pos hx_tot
  have hx_ne : x ≠ 0 := Nat.ne_of_gt hx_pos
  have hm_pos : 0 < m := hx_tot ▸ Nat.totient_pos.mpr hx_pos
  generalize ha_def : x.factorization 2 = a
  generalize hb_def : x.factorization 5 = b
  have ha_exact : ExactPowDvd 2 a x := ha_def ▸ exactPowDvd_factorization Nat.prime_two hx_pos
  have hb_exact : ExactPowDvd 5 b x := hb_def ▸ exactPowDvd_factorization (by norm_num) hx_pos
  have ha_ge2 : 2 ≤ a := by
    have h4 : 2 ^ 2 ∣ x := by simpa using h4x
    have hle := (Nat.factorization_le_iff_dvd (by norm_num) hx_ne).mpr h4 2
    rw [Nat.factorization_pow, Finsupp.smul_apply, Nat.prime_two.factorization_self, ha_def] at hle
    simpa using hle
  have hb_ge2 : 2 ≤ b := by
    have h25 : 5 ^ 2 ∣ x := by simpa using h25x
    have hle := (Nat.factorization_le_iff_dvd (by norm_num) hx_ne).mpr h25 5
    rw [Nat.factorization_pow, Finsupp.smul_apply,
      (by norm_num : Nat.Prime 5).factorization_self, hb_def] at hle
    simpa using hle
  clear ha_def hb_def
  by_cases hb7 : 7 ≤ b
  · have h57 : 5 ^ 7 ∣ x := dvd_trans (Nat.pow_dvd_pow 5 hb7) hb_exact.1
    have hle := k10_totient_bound2 hm_pos hx_tot (by decide) (by decide) (show 2 ^ 2 ∣ x from h4x) h57
    exact le_trans (by norm_num) hle
  · have hb_cases : b = 2 ∨ b = 3 ∨ b = 4 ∨ b = 5 ∨ b = 6 := by
      clear h4x h25x ha_exact hb_exact
      omega
    rcases hb_cases with rfl | rfl | rfl | rfl | rfl
    · -- b = 2
      have hi0 : 0 + 1 ≤ a := le_trans (by decide : 1 ≤ 2) ha_ge2
      have hi1 : 1 + 1 ≤ a := ha_ge2
      have h11 : 11 ∣ x := k10_round1_five_force (i := 0) (t := 1) hm hx_pos hx_tot
        ha_exact.1 hb_exact (by decide) hi0 (by norm_num) (by norm_num)
      have h41 : 41 ∣ x := k10_round1_five_force (i := 1) (t := 0) hm hx_pos hx_tot
        ha_exact.1 hb_exact (by decide) hi1 (by norm_num) (by norm_num)
      by_cases ha3 : 3 ≤ a
      · have h23 : 2 ^ 3 ∣ x := dvd_trans (Nat.pow_dvd_pow 2 ha3) ha_exact.1
        have hle := k10_totient_bound4 hm_pos hx_tot (by decide) (by decide) (by norm_num)
          (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)
          h23 hb_exact.1 h11 h41
        exact le_trans (by norm_num) hle
      · have ha2 : a = 2 := le_antisymm (Nat.le_of_lt_succ (Nat.lt_of_not_ge ha3)) ha_ge2
        subst ha2
        have h3 : 3 ∣ x := k10_round1_two_force (j := 0) (t := 0) hm hx_pos hx_tot
          ha_exact (by decide) hb_exact.1 (by decide) Nat.prime_three (by norm_num)
        have hc25 : Nat.Coprime (2 ^ 2) (5 ^ 2) :=
          ((by decide : Nat.Coprime 2 5).pow_left 2).pow_right 2
        have hc3 : Nat.Coprime (2 ^ 2 * 5 ^ 2) 3 :=
          (((by decide : Nat.Coprime 2 3).pow_left 2).mul_left
            ((by decide : Nat.Coprime 5 3).pow_left 2))
        have hc11 : Nat.Coprime (2 ^ 2 * 5 ^ 2 * 3) 11 :=
          ((((by decide : Nat.Coprime 2 11).pow_left 2).mul_left
            ((by decide : Nat.Coprime 5 11).pow_left 2)).mul_left
            (by decide : Nat.Coprime 3 11))
        have hc41 : Nat.Coprime (2 ^ 2 * 5 ^ 2 * 3 * 11) 41 :=
          (((((by decide : Nat.Coprime 2 41).pow_left 2).mul_left
            ((by decide : Nat.Coprime 5 41).pow_left 2)).mul_left
            (by decide : Nat.Coprime 3 41)).mul_left
            (by decide : Nat.Coprime 11 41))
        have hmul : 2 ^ 2 * 5 ^ 2 * 3 * 11 * 41 ∣ x :=
          hc41.mul_dvd_of_dvd_of_dvd (hc11.mul_dvd_of_dvd_of_dvd
            (hc3.mul_dvd_of_dvd_of_dvd
              (hc25.mul_dvd_of_dvd_of_dvd ha_exact.1 hb_exact.1) h3) h11) h41
        have htot : Nat.totient (2 ^ 2 * 5 ^ 2 * 3 * 11 * 41) = 32000 := by
          rw [Nat.totient_mul hc41, Nat.totient_mul hc11, Nat.totient_mul hc3,
            Nat.totient_mul hc25,
            Nat.totient_prime_pow Nat.prime_two (by norm_num),
            Nat.totient_prime_pow (by norm_num : Nat.Prime 5) (by norm_num),
            Nat.totient_prime Nat.prime_three,
            Nat.totient_prime (by norm_num : Nat.Prime 11),
            Nat.totient_prime (by norm_num : Nat.Prime 41)]
          norm_num
        exact htot ▸ Nat.le_of_dvd hm_pos (hx_tot ▸ Nat.totient_dvd_of_dvd hmul)
    · -- b = 3
      have hi0 : 0 + 1 ≤ a := le_trans (by decide : 1 ≤ 2) ha_ge2
      have h101 : 101 ∣ x := k10_round1_five_force (i := 0) (t := 0) hm hx_pos hx_tot
        ha_exact.1 hb_exact (by decide) hi0 (by norm_num) (by norm_num)
      by_cases ha3 : 3 ≤ a
      · have h23 : 2 ^ 3 ∣ x := dvd_trans (Nat.pow_dvd_pow 2 ha3) ha_exact.1
        have hle := k10_totient_bound3 hm_pos hx_tot (by decide) (by decide) (by norm_num)
          (by decide) (by decide) h23 hb_exact.1 h101
        exact le_trans (by norm_num) hle
      · have ha2 : a = 2 := le_antisymm (Nat.le_of_lt_succ (Nat.lt_of_not_ge ha3)) ha_ge2
        subst ha2
        have h3 : 3 ∣ x := k10_round1_two_force (j := 0) (t := 0) hm hx_pos hx_tot
          ha_exact (by decide) hb_exact.1 (by decide) Nat.prime_three (by norm_num)
        have hle := k10_totient_bound4 hm_pos hx_tot (by decide) (by decide) Nat.prime_three
          (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)
          ha_exact.1 hb_exact.1 h3 h101
        exact le_trans (by norm_num) hle
    · -- b = 4
      have hi0 : 0 + 1 ≤ a := le_trans (by decide : 1 ≤ 2) ha_ge2
      have h251 : 251 ∣ x := k10_round1_five_force (i := 0) (t := 1) hm hx_pos hx_tot
        ha_exact.1 hb_exact (by decide) hi0 (by norm_num) (by norm_num)
      have hle := k10_totient_bound3 hm_pos hx_tot (by decide) (by decide) (by norm_num)
        (by decide) (by decide) (show 2 ^ 2 ∣ x from h4x) hb_exact.1 h251
      exact le_trans (by norm_num) hle
    · -- b = 5
      by_cases ha5 : 5 ≤ a
      · have h25p : 2 ^ 5 ∣ x := dvd_trans (Nat.pow_dvd_pow 2 ha5) ha_exact.1
        have hle := k10_totient_bound2 hm_pos hx_tot (by decide) (by decide) h25p hb_exact.1
        exact le_trans (by norm_num) hle
      · have ha_cases : a = 2 ∨ a = 3 ∨ a = 4 := by
          clear h4x h25x ha_exact hb_exact
          omega
        rcases ha_cases with rfl | rfl | rfl
        · have h3 : 3 ∣ x := k10_round1_two_force (j := 0) (t := 0) hm hx_pos hx_tot
            ha_exact (by decide) hb_exact.1 (by decide) Nat.prime_three (by norm_num)
          have h11 : 11 ∣ x := k10_round1_two_force (j := 1) (t := 0) hm hx_pos hx_tot
            ha_exact (by decide) hb_exact.1 (by decide) (by norm_num) (by norm_num)
          have hle := k10_totient_bound4 hm_pos hx_tot (by decide) (by decide) Nat.prime_three
            (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)
            ha_exact.1 hb_exact.1 h3 h11
          exact le_trans (by norm_num) hle
        · have h101 : 101 ∣ x := k10_round1_two_force (j := 2) (t := 0) hm hx_pos hx_tot
            ha_exact (by decide) hb_exact.1 (by decide) (by norm_num) (by norm_num)
          have hle := k10_totient_bound3 hm_pos hx_tot (by decide) (by decide) (by norm_num)
            (by decide) (by decide) ha_exact.1 hb_exact.1 h101
          exact le_trans (by norm_num) hle
        · have h41 : 41 ∣ x := k10_round1_two_force (j := 1) (t := 0) hm hx_pos hx_tot
            ha_exact (by decide) hb_exact.1 (by decide) (by norm_num) (by norm_num)
          have hle := k10_totient_bound3 hm_pos hx_tot (by decide) (by decide) (by norm_num)
            (by decide) (by decide) ha_exact.1 hb_exact.1 h41
          exact le_trans (by norm_num) hle
    · -- b = 6
      by_cases ha3 : 3 ≤ a
      · have h23 : 2 ^ 3 ∣ x := dvd_trans (Nat.pow_dvd_pow 2 ha3) ha_exact.1
        have hle := k10_totient_bound2 hm_pos hx_tot (by decide) (by decide) h23 hb_exact.1
        exact le_trans (by norm_num) hle
      · have ha2 : a = 2 := le_antisymm (Nat.le_of_lt_succ (Nat.lt_of_not_ge ha3)) ha_ge2
        subst ha2
        have h3 : 3 ∣ x := k10_round1_two_force (j := 0) (t := 0) hm hx_pos hx_tot
          ha_exact (by decide) hb_exact.1 (by decide) Nat.prime_three (by norm_num)
        have hle := k10_totient_bound3 hm_pos hx_tot (by decide) (by decide) Nat.prime_three
          (by decide) (by decide) ha_exact.1 hb_exact.1 h3
        exact le_trans (by norm_num) hle

/-! ### `K10DescentTree` and `K10RungCertificate` Soundness (`K = 30, 50, 60` Bridge) -/

/-- Exact root condition of `descent_check.py`'s `roots(K)`:
`2 ≤ a ∧ 2 ≤ b ∧ 2 ^ (a + 1) * 5 ^ (b - 1) < 10 ^ K`. -/
def isK10Root (K a b : ℕ) : Prop :=
  2 ≤ a ∧ 2 ≤ b ∧ 2 ^ (a + 1) * 5 ^ (b - 1) < 10 ^ K

/-- Any valuation pair `(a, b)` with `2 ≤ a, 2 ≤ b` outside `roots(K)` already forces
`10 ^ K ≤ φ(2 ^ a * 5 ^ b) ≤ φ(x)`. -/
theorem k10_nonroot_closed {K a b x : ℕ}
    (hx_pos : 0 < x)
    (ha : 2 ≤ a)
    (hb : 2 ≤ b)
    (h2a : 2 ^ a ∣ x)
    (h5b : 5 ^ b ∣ x)
    (hnonroot : ¬ isK10Root K a b) :
    10 ^ K ≤ Nat.totient x := by
  have hge : 10 ^ K ≤ 2 ^ (a + 1) * 5 ^ (b - 1) := by
    unfold isK10Root at hnonroot
    omega
  have hcop : Nat.Coprime (2 ^ a) (5 ^ b) :=
    ((by decide : Nat.Coprime 2 5).pow_left a).pow_right b
  have hdvd : 2 ^ a * 5 ^ b ∣ x := hcop.mul_dvd_of_dvd_of_dvd h2a h5b
  have htot_eq : Nat.totient (2 ^ a * 5 ^ b) = 2 ^ (a + 1) * 5 ^ (b - 1) := by
    rw [Nat.totient_mul hcop, Nat.totient_prime_pow Nat.prime_two (by omega),
      Nat.totient_prime_pow (by norm_num : Nat.Prime 5) (by omega)]
    have ha_eq : 2 ^ (a - 1) * (2 - 1) * (5 ^ (b - 1) * (5 - 1)) =
        (2 ^ (a - 1) * 4) * 5 ^ (b - 1) := by ring
    rw [ha_eq]
    congr 1
    have h4 : (4 : ℕ) = 2 ^ 2 := by norm_num
    rw [h4, ← pow_add]
    congr 1
    omega
  have htot_pos : 0 < Nat.totient x := Nat.totient_pos.mpr hx_pos
  exact le_trans hge (htot_eq ▸ Nat.le_of_dvd htot_pos (Nat.totient_dvd_of_dvd hdvd))

/-- Inductive `k = 10` descent tree matching `descent_check.py`:
tracks known prime-power constraints `st`, applies Lemma B, Lemma B2, binary power splits
(`p ^ k ∥ x` vs `p ^ (k + 1) ∣ x`), and Lemma C product splits, closing each leaf once
`10 ^ K ≤ ∏_{p ∈ P} p ^ (exp p - 1) * (p - 1) = φ(∏_{p ∈ P} p ^ exp p)`. -/
inductive K10DescentTree : List ValConstraint → ℕ → Prop
  | closed (st : List ValConstraint) (K : ℕ) (P : Finset ℕ) (exp : ℕ → ℕ) :
      (∀ p ∈ P, 1 ≤ exp p ∧ ∃ exact, (⟨p, exp p, exact⟩ : ValConstraint) ∈ st) →
      10 ^ K ≤ (∏ p ∈ P, p ^ (exp p - 1) * (p - 1)) →
      K10DescentTree st K
  | forceFive (st : List ValConstraint) (K : ℕ) (D : Finset ℕ) (exp : ℕ → ℕ) (e t P : ℕ) :
      5 ∈ D →
      (∀ q ∈ D, 1 ≤ exp q ∧ (⟨q, exp q, true⟩ : ValConstraint) ∈ st) →
      (2 ∉ D ∨ t = 0) →
      (∀ m x : ℕ, IsDivisibleTotientWitness 10 m → 0 < x → Nat.totient x = m →
        (∀ c ∈ st, c.holds x) →
          let d := ∏ q ∈ D, q ^ exp q
          e ∣ (x / d) / rad (x / d)) →
      Nat.Prime P →
      (P - 1) * 2 ^ t = e * Nat.totient (∏ q ∈ D, q ^ exp q) →
      K10DescentTree (⟨P, 1, false⟩ :: st) K →
      K10DescentTree st K
  | forceTwo (st : List ValConstraint) (K : ℕ) (D : Finset ℕ) (exp : ℕ → ℕ) (e t P : ℕ) :
      2 ∈ D →
      (∀ q ∈ D, 1 ≤ exp q ∧ (⟨q, exp q, true⟩ : ValConstraint) ∈ st) →
      (5 ∉ D ∨ t = 0) →
      (∀ m x : ℕ, IsDivisibleTotientWitness 10 m → 0 < x → Nat.totient x = m →
        (∀ c ∈ st, c.holds x) →
          let d := ∏ q ∈ D, q ^ exp q
          e ∣ (x / d) / rad (x / d)) →
      Nat.Prime P →
      (P - 1) * 5 ^ t = e * Nat.totient (∏ q ∈ D, q ^ exp q) →
      K10DescentTree (⟨P, 1, false⟩ :: st) K →
      K10DescentTree st K
  | powerSplit (st : List ValConstraint) (K p k : ℕ) :
      (⟨p, k, false⟩ : ValConstraint) ∈ st →
      K10DescentTree (⟨p, k, true⟩ :: st) K →
      K10DescentTree (⟨p, k + 1, false⟩ :: st) K →
      K10DescentTree st K
  | lemmaCFive (st : List ValConstraint) (K : ℕ) (D : Finset ℕ) (exp : ℕ → ℕ)
      (e t : ℕ) (S : Finset ℕ) :
      5 ∈ D →
      (∀ q ∈ D, 1 ≤ exp q ∧ (⟨q, exp q, true⟩ : ValConstraint) ∈ st) →
      (2 ∉ D ∨ t = 0) →
      (∀ m x : ℕ, IsDivisibleTotientWitness 10 m → 0 < x → Nat.totient x = m →
        (∀ c ∈ st, c.holds x) →
          let d := ∏ q ∈ D, q ^ exp q
          e ∣ (x / d) / rad (x / d)) →
      (∀ P ∈ S, Nat.Prime P ∧ P ≠ 5) →
      (∏ P ∈ S, (P - 1)) * 2 ^ t = e * Nat.totient (∏ q ∈ D, q ^ exp q) →
      (∀ P ∈ S, K10DescentTree (⟨P, 1, false⟩ :: st) K) →
      K10DescentTree st K
  | lemmaCTwo (st : List ValConstraint) (K : ℕ) (D : Finset ℕ) (exp : ℕ → ℕ)
      (e t : ℕ) (S : Finset ℕ) :
      2 ∈ D →
      (∀ q ∈ D, 1 ≤ exp q ∧ (⟨q, exp q, true⟩ : ValConstraint) ∈ st) →
      (5 ∉ D ∨ t = 0) →
      (∀ m x : ℕ, IsDivisibleTotientWitness 10 m → 0 < x → Nat.totient x = m →
        (∀ c ∈ st, c.holds x) →
          let d := ∏ q ∈ D, q ^ exp q
          e ∣ (x / d) / rad (x / d)) →
      (∀ P ∈ S, Nat.Prime P ∧ P ≠ 2) →
      (∏ P ∈ S, (P - 1)) * 5 ^ t = e * Nat.totient (∏ q ∈ D, q ^ exp q) →
      (∀ P ∈ S, K10DescentTree (⟨P, 1, false⟩ :: st) K) →
      K10DescentTree st K

/-- Helper: totient of `∏ p ∈ P, p ^ exp p` for primes with `1 ≤ exp p`. -/
private theorem totient_prod_prime_pows {P : Finset ℕ} {exp : ℕ → ℕ}
    (hP : ∀ p ∈ P, Nat.Prime p ∧ 1 ≤ exp p) :
    Nat.totient (∏ p ∈ P, p ^ exp p) = ∏ p ∈ P, p ^ (exp p - 1) * (p - 1) := by
  induction P using Finset.induction_on with
  | empty => simp
  | insert p s hps ih =>
    rw [Finset.prod_insert hps, Finset.prod_insert hps]
    have hp := hP p (Finset.mem_insert_self p s)
    have hs : ∀ q ∈ s, Nat.Prime q ∧ 1 ≤ exp q :=
      fun q hq => hP q (Finset.mem_insert_of_mem hq)
    have hcop : Nat.Coprime (p ^ exp p) (∏ q ∈ s, q ^ exp q) := by
      refine (Nat.Coprime.prod_right fun q hq => ?_).pow_left (exp p)
      exact ((Nat.coprime_primes hp.1 (hs q hq).1).mpr (fun h => hps (h ▸ hq))).pow_right (exp q)
    rw [Nat.totient_mul hcop, Nat.totient_prime_pow hp.1 hp.2, ih hs]

/-- Helper: if prime `r ∉ D` while every `q ∈ D` is prime, then `¬ r ∣ ∏ q ∈ D, q ^ exp q`. -/
private theorem prime_not_dvd_prod_of_notMem {D : Finset ℕ} {exp : ℕ → ℕ} {r : ℕ}
    (hr : Nat.Prime r) (hD : ∀ q ∈ D, Nat.Prime q) (hnot : r ∉ D) :
    ¬ (r ∣ ∏ q ∈ D, q ^ exp q) := by
  have hcop : Nat.Coprime r (∏ q ∈ D, q ^ exp q) := by
    refine Nat.Coprime.prod_right fun q hq => ?_
    exact ((Nat.coprime_primes hr (hD q hq)).mpr (fun h => hnot (h ▸ hq))).pow_right (exp q)
  exact hr.coprime_iff_not_dvd.mp hcop

/-- **Soundness of `K10DescentTree`**:
Every valid closed `K10DescentTree` at a satisfied node `st` proves `10 ^ K ≤ m` for any
`k = 10` witness `m = φ(x)`. -/
theorem k10DescentTree_sound {st : List ValConstraint} {K m x : ℕ}
    (hm : IsDivisibleTotientWitness 10 m)
    (hx_pos : 0 < x)
    (hx_tot : Nat.totient x = m)
    (htree : K10DescentTree st K)
    (hst : ∀ c ∈ st, c.holds x) :
    10 ^ K ≤ m := by
  have hm_pos : 0 < m := hx_tot ▸ Nat.totient_pos.mpr hx_pos
  induction htree with
  | closed st K P exp hmem hKle =>
    have hP_prime : ∀ p ∈ P, Nat.Prime p ∧ 1 ≤ exp p := by
      intro p hp
      obtain ⟨hexp1, ex, hm_st⟩ := hmem p hp
      exact ⟨(hst _ hm_st).1, hexp1⟩
    have hdvd : (∏ p ∈ P, p ^ exp p) ∣ x := by
      apply finset_prod_dvd_of_nat_coprime
      · intro p hp q hq hpq
        exact ((Nat.coprime_primes (hP_prime p hp).1 (hP_prime q hq).1).mpr hpq).pow (exp p) (exp q)
      · intro p hp
        obtain ⟨_, ex, hm_st⟩ := hmem p hp
        exact ValConstraint.pow_dvd_of_holds (hst _ hm_st)
    have htot_dvd : Nat.totient (∏ p ∈ P, p ^ exp p) ∣ m :=
      hx_tot ▸ Nat.totient_dvd_of_dvd hdvd
    rw [totient_prod_prime_pows hP_prime] at htot_dvd
    exact le_trans hKle (Nat.le_of_dvd hm_pos htot_dvd)
  | forceFive st K D exp e t P h5D hD hguard_D hside hP hprod _ ih =>
    have hD_exact : ∀ q ∈ D, Nat.Prime q ∧ ExactPowDvd q (exp q) x := by
      intro q hq
      have hc := hst _ (hD q hq).2
      exact ⟨hc.1, by simpa [ValConstraint.holds] using hc.2⟩
    obtain ⟨hd_dvd, hd_cop⟩ := unitary_of_exactPowDvd_finset hD_exact
    have h5d : 5 ∣ ∏ q ∈ D, q ^ exp q :=
      dvd_trans (dvd_pow_self 5 (by have := (hD 5 h5D).1; omega))
        (Finset.dvd_prod_of_mem (fun q => q ^ exp q) h5D)
    have hguard : ¬ (2 ∣ ∏ q ∈ D, q ^ exp q) ∨ t = 0 :=
      hguard_D.imp_left fun h2not =>
        prime_not_dvd_prod_of_notMem Nat.prime_two (fun q hq => (hD_exact q hq).1) h2not
    have he := hside m x hm hx_pos hx_tot hst
    have hPdvd := k10_lemma_B hm hx_pos hx_tot hd_dvd hd_cop h5d he hguard hP hprod
    apply ih
    intro c hc
    rcases List.mem_cons.mp hc with rfl | htail
    · exact ⟨hP, by simpa using hPdvd⟩
    · exact hst c htail
  | forceTwo st K D exp e t P h2D hD hguard_D hside hP hprod _ ih =>
    have hD_exact : ∀ q ∈ D, Nat.Prime q ∧ ExactPowDvd q (exp q) x := by
      intro q hq
      have hc := hst _ (hD q hq).2
      exact ⟨hc.1, by simpa [ValConstraint.holds] using hc.2⟩
    obtain ⟨hd_dvd, hd_cop⟩ := unitary_of_exactPowDvd_finset hD_exact
    have h2d : 2 ∣ ∏ q ∈ D, q ^ exp q :=
      dvd_trans (dvd_pow_self 2 (by have := (hD 2 h2D).1; omega))
        (Finset.dvd_prod_of_mem (fun q => q ^ exp q) h2D)
    have hguard : ¬ (5 ∣ ∏ q ∈ D, q ^ exp q) ∨ t = 0 :=
      hguard_D.imp_left fun h5not =>
        prime_not_dvd_prod_of_notMem (by norm_num) (fun q hq => (hD_exact q hq).1) h5not
    have he := hside m x hm hx_pos hx_tot hst
    have hPdvd := k10_lemma_B2 hm hx_pos hx_tot hd_dvd hd_cop h2d he hguard hP hprod
    apply ih
    intro c hc
    rcases List.mem_cons.mp hc with rfl | htail
    · exact ⟨hP, by simpa using hPdvd⟩
    · exact hst c htail
  | powerSplit st K p k hmem _ _ ihExact ihSucc =>
    have hc := hst _ hmem
    have hpk : p ^ k ∣ x := ValConstraint.pow_dvd_of_holds hc
    rcases exactPowDvd_or_succ_pow_dvd hpk with hexact | hsucc
    · apply ihExact
      intro c hc'
      rcases List.mem_cons.mp hc' with rfl | htail
      · exact ⟨hc.1, hexact⟩
      · exact hst c htail
    · apply ihSucc
      intro c hc'
      rcases List.mem_cons.mp hc' with rfl | htail
      · exact ⟨hc.1, hsucc⟩
      · exact hst c htail
  | lemmaCFive st K D exp e t S h5D hD hguard_D hside hSprime hprod _ ih =>
    have hD_exact : ∀ q ∈ D, Nat.Prime q ∧ ExactPowDvd q (exp q) x := by
      intro q hq
      have hc := hst _ (hD q hq).2
      exact ⟨hc.1, by simpa [ValConstraint.holds] using hc.2⟩
    obtain ⟨hd_dvd, hd_cop⟩ := unitary_of_exactPowDvd_finset hD_exact
    have h5d : 5 ∣ ∏ q ∈ D, q ^ exp q :=
      dvd_trans (dvd_pow_self 5 (by have := (hD 5 h5D).1; omega))
        (Finset.dvd_prod_of_mem (fun q => q ^ exp q) h5D)
    have hguard : ¬ (2 ∣ ∏ q ∈ D, q ^ exp q) ∨ t = 0 :=
      hguard_D.imp_left fun h2not =>
        prime_not_dvd_prod_of_notMem Nat.prime_two (fun q hq => (hD_exact q hq).1) h2not
    have he := hside m x hm hx_pos hx_tot hst
    obtain ⟨P, hPS, hPdvd⟩ :=
      k10_lemma_C_five hm hx_pos hx_tot hd_dvd hd_cop h5d he hguard hSprime hprod
    apply ih P hPS
    intro c hc
    rcases List.mem_cons.mp hc with rfl | htail
    · exact ⟨(hSprime P hPS).1, by simpa using hPdvd⟩
    · exact hst c htail
  | lemmaCTwo st K D exp e t S h2D hD hguard_D hside hSprime hprod _ ih =>
    have hD_exact : ∀ q ∈ D, Nat.Prime q ∧ ExactPowDvd q (exp q) x := by
      intro q hq
      have hc := hst _ (hD q hq).2
      exact ⟨hc.1, by simpa [ValConstraint.holds] using hc.2⟩
    obtain ⟨hd_dvd, hd_cop⟩ := unitary_of_exactPowDvd_finset hD_exact
    have h2d : 2 ∣ ∏ q ∈ D, q ^ exp q :=
      dvd_trans (dvd_pow_self 2 (by have := (hD 2 h2D).1; omega))
        (Finset.dvd_prod_of_mem (fun q => q ^ exp q) h2D)
    have hguard : ¬ (5 ∣ ∏ q ∈ D, q ^ exp q) ∨ t = 0 :=
      hguard_D.imp_left fun h5not =>
        prime_not_dvd_prod_of_notMem (by norm_num) (fun q hq => (hD_exact q hq).1) h5not
    have he := hside m x hm hx_pos hx_tot hst
    obtain ⟨P, hPS, hPdvd⟩ :=
      k10_lemma_C_two hm hx_pos hx_tot hd_dvd hd_cop h2d he hguard hSprime hprod
    apply ih P hPS
    intro c hc
    rcases List.mem_cons.mp hc with rfl | htail
    · exact ⟨(hSprime P hPS).1, by simpa using hPdvd⟩
    · exact hst c htail

/-- Full rung certificate structure modeling `descent_check.py` (at `K = 30`, `K = 50` with
5,681 roots, and `K = 60` with 8,243 roots): provides a closed `K10DescentTree` for every root
`(a, b)` satisfying `isK10Root K a b`. -/
structure K10RungCertificate (K : ℕ) : Prop where
  trees : ∀ a b : ℕ, isK10Root K a b →
    K10DescentTree [⟨2, a, true⟩, ⟨5, b, true⟩] K

/-- **Full Soundness & Root-Completeness Bridge for `t3-descent-1/2/3` (`K = 30, 50, 60`)**:
Any valid `K10RungCertificate K` unconditionally forces `10 ^ K ≤ m` for every `k = 10`
witness `m`. -/
theorem k10_bound_from_rung_certificate {K : ℕ} (cert : K10RungCertificate K) {m : ℕ}
    (hm : IsDivisibleTotientWitness 10 m) :
    10 ^ K ≤ m := by
  rcases hm.1 with ⟨x, hx_pos, hx_tot⟩
  obtain ⟨h4x, h25x, _, _⟩ := k10_lemma_A hm hx_pos hx_tot
  have hx_ne : x ≠ 0 := Nat.ne_of_gt hx_pos
  let a := x.factorization 2
  let b := x.factorization 5
  have ha_exact : ExactPowDvd 2 a x := exactPowDvd_factorization Nat.prime_two hx_pos
  have hb_exact : ExactPowDvd 5 b x := exactPowDvd_factorization (by norm_num) hx_pos
  have ha_ge2 : 2 ≤ a := by
    have h4 : 2 ^ 2 ∣ x := by simpa using h4x
    have hle := (Nat.factorization_le_iff_dvd (by norm_num) hx_ne).mpr h4 2
    rw [Nat.factorization_pow, Finsupp.smul_apply, Nat.prime_two.factorization_self] at hle
    simpa using hle
  have hb_ge2 : 2 ≤ b := by
    have h25 : 5 ^ 2 ∣ x := by simpa using h25x
    have hle := (Nat.factorization_le_iff_dvd (by norm_num) hx_ne).mpr h25 5
    rw [Nat.factorization_pow, Finsupp.smul_apply,
      (by norm_num : Nat.Prime 5).factorization_self] at hle
    simpa using hle
  by_cases hroot : isK10Root K a b
  · refine k10DescentTree_sound hm hx_pos hx_tot (cert.trees a b hroot) ?_
    intro c hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact ⟨Nat.prime_two, ha_exact⟩
    · exact ⟨by norm_num, hb_exact⟩
  · exact hx_tot ▸ k10_nonroot_closed hx_pos ha_ge2 hb_ge2 ha_exact.1 hb_exact.1 hroot

/-- Concrete unconditional instantiation `K10RungCertificate 4` inside the Lean 4 kernel,
witnessing non-vacuity of `K10RungCertificate` and `k10_bound_from_rung_certificate` across all
roots `(a, b)` of `K = 4` (`2 ^ (a + 1) * 5 ^ (b - 1) < 10000`). -/
theorem k10RungCertificate_4 : K10RungCertificate 4 where
  trees a b hroot := by
    obtain ⟨ha2, hb2, hlt⟩ := hroot
    have hb_lt6 : b < 6 := by
      by_contra hb6
      have h5 : 5 ^ 5 ≤ 5 ^ (b - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      have h2 : 2 ^ 3 ≤ 2 ^ (a + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      have hmul : 2 ^ 3 * 5 ^ 5 ≤ 2 ^ (a + 1) * 5 ^ (b - 1) := Nat.mul_le_mul h2 h5
      norm_num at hmul hlt
      omega
    interval_cases b
    · -- b = 2: force 11 (e = 1, t = 1) then 41 (e = 2, t = 0), closing at {2, 5, 11, 41}.
      refine K10DescentTree.forceFive _ 4 {5} (fun _ => 2) 1 1 11
        (by simp) (by intro q hq; simp at hq; subst hq; simp)
        (Or.inl (by simp)) (fun _ _ _ _ _ _ => one_dvd _) (by norm_num) (by decide) ?_
      refine K10DescentTree.forceFive _ 4 {5} (fun _ => 2) 2 0 41
        (by simp) (by intro q hq; simp at hq; subst hq; simp)
        (Or.inr rfl)
        (by
          intro m x _ hx_pos _ hst
          simp only [Finset.prod_singleton]
          have h2c := hst ⟨2, a, true⟩ (by simp)
          have h5c := hst ⟨5, 2, true⟩ (by simp)
          have h2a : 2 ^ a ∣ x := h2c.2.1
          have h52 : 5 ^ 2 ∣ x := h5c.2.1
          have hdw : 25 * (x / 25) = x := Nat.mul_div_cancel' (by simpa using h52)
          have hw_pos : 0 < x / 25 := Nat.pos_of_ne_zero fun h0 => by
            rw [h0, mul_zero] at hdw; omega
          have h4x : 2 ^ (1 + 1) ∣ x := dvd_trans (Nat.pow_dvd_pow 2 ha2) h2a
          have h4w : 2 ^ (1 + 1) ∣ x / 25 :=
            (by decide : Nat.Coprime 4 25).dvd_of_dvd_mul_left (hdw.symm ▸ by simpa using h4x)
          simpa using prime_pow_dvd_div_rad hw_pos Nat.prime_two h4w)
        (by norm_num) (by decide) ?_
      refine K10DescentTree.closed _ 4 {2, 5, 11, 41}
        (fun p => if p = 2 then a else if p = 5 then 2 else 1) ?_ ?_
      · intro p hp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with rfl | rfl | rfl | rfl
        · exact ⟨by simp; omega, true, by simp⟩
        · exact ⟨by simp, true, by simp⟩
        · exact ⟨by simp, false, by simp⟩
        · exact ⟨by simp, false, by simp⟩
      · have hle_prod : (∏ p ∈ ({2, 5, 11, 41} : Finset ℕ),
            p ^ ((if p = 2 then 2 else if p = 5 then 2 else 1) - 1) * (p - 1)) ≤
          ∏ p ∈ ({2, 5, 11, 41} : Finset ℕ),
            p ^ ((if p = 2 then a else if p = 5 then 2 else 1) - 1) * (p - 1) := by
          refine Finset.prod_le_prod fun p _ => ?_
          by_cases hp2 : p = 2
          · subst hp2
            simp only [↓reduceIte]
            exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) (by omega))
          · simp [hp2]
        have hval : (∏ p ∈ ({2, 5, 11, 41} : Finset ℕ),
            p ^ ((if p = 2 then 2 else if p = 5 then 2 else 1) - 1) * (p - 1)) = 16000 := by
          decide
        rw [hval] at hle_prod
        exact le_trans (by norm_num : 10 ^ 4 ≤ 16000) hle_prod
    · -- b = 3: force 101 (e = 1, t = 0), closing at {2, 5, 101} (φ ≥ 20000).
      refine K10DescentTree.forceFive _ 4 {5} (fun _ => 3) 1 0 101
        (by simp) (by intro q hq; simp at hq; subst hq; simp)
        (Or.inr rfl) (fun _ _ _ _ _ _ => one_dvd _) (by norm_num) (by decide) ?_
      refine K10DescentTree.closed _ 4 {2, 5, 101}
        (fun p => if p = 2 then a else if p = 5 then 3 else 1) ?_ ?_
      · intro p hp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with rfl | rfl | rfl
        · exact ⟨by simp; omega, true, by simp⟩
        · exact ⟨by simp, true, by simp⟩
        · exact ⟨by simp, false, by simp⟩
      · have hle_prod : (∏ p ∈ ({2, 5, 101} : Finset ℕ),
            p ^ ((if p = 2 then 2 else if p = 5 then 3 else 1) - 1) * (p - 1)) ≤
          ∏ p ∈ ({2, 5, 101} : Finset ℕ),
            p ^ ((if p = 2 then a else if p = 5 then 3 else 1) - 1) * (p - 1) := by
          refine Finset.prod_le_prod fun p _ => ?_
          by_cases hp2 : p = 2
          · subst hp2
            simp only [↓reduceIte]
            exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) (by omega))
          · simp [hp2]
        have hval : (∏ p ∈ ({2, 5, 101} : Finset ℕ),
            p ^ ((if p = 2 then 2 else if p = 5 then 3 else 1) - 1) * (p - 1)) = 20000 := by
          decide
        rw [hval] at hle_prod
        exact le_trans (by norm_num : 10 ^ 4 ≤ 20000) hle_prod
    · -- b = 4: force 251 (e = 1, t = 1), closing at {2, 5, 251} (φ ≥ 250000).
      refine K10DescentTree.forceFive _ 4 {5} (fun _ => 4) 1 1 251
        (by simp) (by intro q hq; simp at hq; subst hq; simp)
        (Or.inl (by simp)) (fun _ _ _ _ _ _ => one_dvd _)
        (by norm_num)
        (by
          have htot625 : Nat.totient (∏ q ∈ ({5} : Finset ℕ), q ^ 4) = 500 := by
            rw [Finset.prod_singleton, Nat.totient_prime_pow (by norm_num) (by norm_num)]
            norm_num
          rw [htot625]
          norm_num)
        ?_
      refine K10DescentTree.closed _ 4 {2, 5, 251}
        (fun p => if p = 2 then a else if p = 5 then 4 else 1) ?_ ?_
      · intro p hp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with rfl | rfl | rfl
        · exact ⟨by simp; omega, true, by simp⟩
        · exact ⟨by simp, true, by simp⟩
        · exact ⟨by simp, false, by simp⟩
      · have hle_prod : (∏ p ∈ ({2, 5, 251} : Finset ℕ),
            p ^ ((if p = 2 then 2 else if p = 5 then 4 else 1) - 1) * (p - 1)) ≤
          ∏ p ∈ ({2, 5, 251} : Finset ℕ),
            p ^ ((if p = 2 then a else if p = 5 then 4 else 1) - 1) * (p - 1) := by
          refine Finset.prod_le_prod fun p _ => ?_
          by_cases hp2 : p = 2
          · subst hp2
            simp only [↓reduceIte]
            exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) (by omega))
          · simp [hp2]
        have hval : (∏ p ∈ ({2, 5, 251} : Finset ℕ),
            p ^ ((if p = 2 then 2 else if p = 5 then 4 else 1) - 1) * (p - 1)) = 250000 := by
          decide
        rw [hval] at hle_prod
        exact le_trans (by norm_num : 10 ^ 4 ≤ 250000) hle_prod
    · -- b = 5: since 2 ^ (a + 1) * 625 < 10000, we must have a = 2; force 3 via forceTwo!
      have ha_eq2 : a = 2 := by
        by_contra hne
        have h2 : 2 ^ 4 ≤ 2 ^ (a + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
        have hmul : 2 ^ 4 * 625 ≤ 2 ^ (a + 1) * 5 ^ (5 - 1) := Nat.mul_le_mul_right 625 h2
        norm_num at hmul hlt
        omega
      subst ha_eq2
      refine K10DescentTree.forceTwo _ 4 {2} (fun _ => 2) 1 0 3
        (by simp) (by intro q hq; simp at hq; subst hq; simp)
        (Or.inr rfl) (fun _ _ _ _ _ _ => one_dvd _) Nat.prime_three (by decide) ?_
      refine K10DescentTree.closed _ 4 {2, 5, 3}
        (fun p => if p = 2 then 2 else if p = 5 then 5 else 1) ?_ (by decide)
      intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl
      · exact ⟨by simp, true, by simp⟩
      · exact ⟨by simp, true, by simp⟩
      · exact ⟨by simp, false, by simp⟩

end CarmichaelTotient

end ValuationTree

section TreeAndKleeBounds

/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Authors: Tyler B. Hughes
-/
/-!
# Pure-Kernel Unconditional `10 ^ 10,000 < x` Bound & Unified Strengthening Re-Exports

Re-exports:
- `CarmichaelTotient.StructuralAndPomerance` (Pomerance's 1974 sufficient condition, Klee's 1947
  reduced/minimal counterexample structural theorems `4 ∣ x ∧ ¬ 8 ∣ x` and Fermat-prime exclusion,
  and Erdős's 1958 valence-preserving fiber bijection & counterexample multiplication theorem).
- `CarmichaelTotient.ValuationTree` (general multi-branch `CarmichaelValuationTree` soundness,
  Klee's 3-way `54k + 1` case split, and Ford's §7.3 `k = 10` divisible-preimage descent tree
  `K10DescentTree` / `K10RungCertificate` bridging the `K = 50` and `K = 60` 8,243-root runs).

And establishes unconditionally inside the Lean 4 kernel (zero `compiler evaluation`):
- A pure-`Bool` multi-layer bitmask Lucas ladder verifier (`evalLadder`, `splitChunks`,
  `checkCaseLadder`) using prefix/suffix factor-chain modular exponentiation (`powFactorList`,
  `checkPrefixSuffix`, max per-factor bit bound `120`) sound with respect to `ForcedCase1`,
  `ForcedCase2`, `Case1Certificate`, `Case2Certificate`, and `CarmichaelBoundCertificate`.
- 161 certified primes across Case I (81 primes up to 469 bits, 11 chunks, 34,024 bits, 10,240
  digits) and Case II (80 primes up to 470 bits, 10 chunks, 33,616 bits, 10,117 digits),
  constructing `masaiValette1982Certificate : CarmichaelBoundCertificate` (`10117 ≤ cert.digits`).
- Unconditional kernel theorems:
  - `carmichael_case1_gt_10_pow_10240`: `IsCarmichaelCounterexample x → ¬ 27 ∣ x → 10 ^ 10240 < x`
  - `carmichael_case2_gt_10_pow_10117`: `IsCarmichaelCounterexample x → 27 ∣ x → 10 ^ 10117 < x`
  - `carmichael_counterexample_gt_10_pow_10117`: `IsCarmichaelCounterexample x → 10 ^ 10117 < x`
  - `carmichael_counterexample_gt_10_pow_10000`: `IsCarmichaelCounterexample x → 10 ^ 10000 < x`
    (surpassing Masai & Valette 1982 inside the Lean 4 kernel)
  - `carmichael_counterexample_gt_10_pow_1000`: `IsCarmichaelCounterexample x → 10 ^ 1000 < x`
  - `carmichael_counterexample_gt_10_pow_400`: `IsCarmichaelCounterexample x → 10 ^ 400 < x`
    (surpassing Klee 1947 inside the Lean 4 kernel).
-/

namespace CarmichaelTotient

/-! ## Pure-Bool Bitmask Lucas Ladder & Prefix/Suffix Factor-Chain Verifier -/

/-- One step `(mult, mask, witness)` of a sliding-window Lucas primality ladder:
`mask` selects a subset `sub` of the current 16-prime seed window, forming candidate
`p = mult * sub.prod + 1` certified prime by single-witness Lucas test with base `witness`. -/
structure LadderStep where
  mult : ℕ
  mask : ℕ
  witness : ℕ
  deriving Repr, DecidableEq

/-- Select the sublist of `ws` corresponding to set bits of `mask` (LSB = head of `ws`). -/
def maskSublist : ℕ → List ℕ → List ℕ
  | _, [] => []
  | mask, w :: ws =>
    let rest := maskSublist (mask / 2) ws
    if mask % 2 == 1 then w :: rest else rest

/-- Every element of `maskSublist mask ws` belongs to `ws`. -/
theorem mem_maskSublist : ∀ {mask : ℕ} {ws : List ℕ} {x : ℕ},
    x ∈ maskSublist mask ws → x ∈ ws
  | _, [], _, h => by simp [maskSublist] at h
  | mask, w :: ws, x, h => by
    unfold maskSublist at h
    dsimp only at h
    split_ifs at h with hb
    · rcases List.mem_cons.mp h with rfl | hrest
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem w (mem_maskSublist hrest)
    · exact List.mem_cons_of_mem w (mem_maskSublist h)

/-- `maskSublist` preserves `List.Nodup`. -/
theorem nodup_maskSublist : ∀ {mask : ℕ} {ws : List ℕ},
    ws.Nodup → (maskSublist mask ws).Nodup
  | _, [], _ => by simp [maskSublist]
  | mask, w :: ws, hnd => by
    rcases List.nodup_cons.mp hnd with ⟨hw, hws⟩
    unfold maskSublist
    dsimp only
    split_ifs with hb
    · refine List.nodup_cons.mpr ⟨?_, nodup_maskSublist hws⟩
      intro hmem
      exact hw (mem_maskSublist hmem)
    · exact nodup_maskSublist hws

/-- For a duplicate-free list `l : List ℕ`, `∏ x ∈ l.toFinset, x = l.prod`. -/
theorem prod_toFinset_eq_list_prod : ∀ {l : List ℕ},
    l.Nodup → (∏ x ∈ l.toFinset, x) = l.prod
  | [], _ => by simp
  | x :: xs, hnd => by
    rcases List.nodup_cons.mp hnd with ⟨hx, hxs⟩
    have hx' : x ∉ xs.toFinset := by simpa using hx
    rw [List.toFinset_cons, Finset.prod_insert hx', List.prod_cons,
      prod_toFinset_eq_list_prod hxs]

/-- Linear pure-`Bool` check that all elements of `xs` are strictly greater than `prev`
and strictly increasing. -/
def isStrictlyIncreasingAux : ℕ → List ℕ → Bool
  | _, [] => true
  | prev, x :: xs => Nat.ble (prev + 1) x && isStrictlyIncreasingAux x xs

/-- Linear pure-`Bool` check that `l : List ℕ` is strictly increasing. -/
def isStrictlyIncreasing : List ℕ → Bool
  | [] => true
  | x :: xs => isStrictlyIncreasingAux x xs

private theorem gt_of_isStrictlyIncreasingAux : ∀ {prev : ℕ} {xs : List ℕ} {y : ℕ},
    isStrictlyIncreasingAux prev xs = true → y ∈ xs → prev < y
  | _, [], _, _, hy => by simp at hy
  | prev, x :: xs, y, h, hy => by
    simp only [isStrictlyIncreasingAux, Bool.and_eq_true, Nat.ble_eq] at h
    rcases List.mem_cons.mp hy with rfl | hmem
    · omega
    · have hxy := gt_of_isStrictlyIncreasingAux h.2 hmem
      omega

private theorem nodup_of_isStrictlyIncreasingAux : ∀ {prev : ℕ} {xs : List ℕ},
    isStrictlyIncreasingAux prev xs = true → xs.Nodup
  | _, [], _ => List.nodup_nil
  | prev, x :: xs, h => by
    simp only [isStrictlyIncreasingAux, Bool.and_eq_true, Nat.ble_eq] at h
    refine List.nodup_cons.mpr ⟨?_, nodup_of_isStrictlyIncreasingAux h.2⟩
    intro hx
    have hlt := gt_of_isStrictlyIncreasingAux h.2 hx
    omega

/-- Any list passing `isStrictlyIncreasing` is duplicate-free (`List.Nodup`). -/
theorem nodup_of_isStrictlyIncreasing {l : List ℕ} (h : isStrictlyIncreasing l = true) :
    l.Nodup := by
  cases l with
  | nil => exact List.nodup_nil
  | cons x xs =>
    exact List.nodup_cons.mpr
      ⟨fun hx => Nat.lt_irrefl x (gt_of_isStrictlyIncreasingAux h hx),
       nodup_of_isStrictlyIncreasingAux h⟩

/-- Raise `b` modulo `m` successively to each exponent in `fs`: computes `b ^ fs.prod % m`
using only per-factor binary exponentiation bound `fuel`. -/
def powFactorList (fuel b m : ℕ) : List ℕ → ℕ
  | [] => b % m
  | f :: fs => powFactorList fuel (modPowFuel fuel b f m) m fs

/-- Correctness of `powFactorList` whenever every factor in `fs` is `< 2 ^ fuel`. -/
theorem powFactorList_eq (fuel : ℕ) :
    ∀ (fs : List ℕ) (b m : ℕ),
      (∀ f ∈ fs, f < 2 ^ fuel) →
      powFactorList fuel b m fs = (b ^ fs.prod) % m
  | [], b, m, _ => by simp [powFactorList]
  | f :: fs, b, m, hfs => by
    have hf : f < 2 ^ fuel := hfs f List.mem_cons_self
    have hrest : ∀ g ∈ fs, g < 2 ^ fuel := fun g hg => hfs g (List.mem_cons_of_mem f hg)
    unfold powFactorList
    rw [powFactorList_eq fuel fs (modPowFuel fuel b f m) m hrest,
      modPowFuel_eq fuel b f m hf, ← Nat.pow_mod, ← pow_mul, ← List.prod_cons]

/-- Prefix/suffix factor-chain verifier: checks for every factor `f` in `fs` that `1 ≤ f`,
`f < 2 ^ fuel`, and `pref` raised to the product of the remaining factors is `≠ 1 (mod m)`,
returning `(ok, pref ^ fs.prod % m)`. -/
def checkPrefixSuffix (fuel m pref : ℕ) : List ℕ → Bool × ℕ
  | [] => (true, pref % m)
  | f :: fs =>
    let rem := powFactorList fuel pref m fs
    let res := checkPrefixSuffix fuel m (modPowFuel fuel pref f m) fs
    (Nat.ble 1 f && Nat.ble (f + 1) (2 ^ fuel) && (rem != 1) && res.1, res.2)

/-- Soundness invariant of `checkPrefixSuffix`. -/
theorem checkPrefixSuffix_sound (fuel m a : ℕ) :
    ∀ (fs : List ℕ) (P full : ℕ),
      checkPrefixSuffix fuel m ((a ^ P) % m) fs = (true, full) →
      (∀ f ∈ fs, 0 < f ∧ f < 2 ^ fuel) ∧
      full = (a ^ (P * fs.prod)) % m ∧
      (∀ q ∈ fs, ∃ c : ℕ, q * c = P * fs.prod ∧ (a ^ c) % m ≠ 1)
  | [], P, full, h => by
    simp only [checkPrefixSuffix, Prod.mk.injEq, Nat.mod_mod] at h
    exact ⟨by simp, by simpa using h.2.symm, by simp⟩
  | f :: fs, P, full, h => by
    unfold checkPrefixSuffix at h
    dsimp only at h
    rcases hres : checkPrefixSuffix fuel m (modPowFuel fuel ((a ^ P) % m) f m) fs with
      ⟨okR, fullR⟩
    rw [hres] at h
    simp only [Prod.mk.injEq, Bool.and_eq_true, Nat.ble_eq, bne_iff_ne] at h
    rcases h with ⟨⟨⟨⟨hf1, hffuel⟩, hrem⟩, hokR⟩, hfullR⟩
    subst hokR
    subst hfullR
    have hf_lt : f < 2 ^ fuel := by omega
    have hpref' : modPowFuel fuel ((a ^ P) % m) f m = (a ^ (P * f)) % m := by
      rw [modPowFuel_eq fuel ((a ^ P) % m) f m hf_lt, ← Nat.pow_mod, ← pow_mul]
    rw [hpref'] at hres
    have ⟨ih_bounds, ih_full, ih_ord⟩ := checkPrefixSuffix_sound fuel m a fs (P * f) fullR hres
    refine ⟨?_, ?_, ?_⟩
    · intro g hg
      rcases List.mem_cons.mp hg with rfl | hmem
      · exact ⟨by omega, hf_lt⟩
      · exact ih_bounds g hmem
    · rw [ih_full, List.prod_cons, mul_assoc]
    · intro q hq
      rcases List.mem_cons.mp hq with rfl | hmem
      · refine ⟨P * fs.prod, ?_, ?_⟩
        · rw [List.prod_cons]
          ring
        · have hfs_lt : ∀ g ∈ fs, g < 2 ^ fuel := fun g hg => (ih_bounds g hg).2
          rw [powFactorList_eq fuel fs ((a ^ P) % m) m hfs_lt, ← Nat.pow_mod, ← pow_mul] at hrem
          exact hrem
      · rcases ih_ord q hmem with ⟨c, hc_eq, hc_ne⟩
        refine ⟨c, ?_, hc_ne⟩
        rw [hc_eq, List.prod_cons, mul_assoc]

/-- Prime factorization list of an allowed multiplier `mult ∈ {6, 12, 18}`. -/
def multFactors (mult : ℕ) : List ℕ :=
  if mult == 6 then [2, 3]
  else if mult == 12 then [2, 2, 3]
  else [2, 3, 3]

private theorem multFactors_spec {mult : ℕ} (hmult : mult = 6 ∨ mult = 12 ∨ mult = 18) :
    (multFactors mult).prod = mult ∧ ∀ r ∈ multFactors mult, Nat.Prime r := by
  rcases hmult with rfl | rfl | rfl
  · refine ⟨by decide, fun r hr => ?_⟩
    simp [multFactors] at hr
    rcases hr with rfl | rfl <;> norm_num
  · refine ⟨by decide, fun r hr => ?_⟩
    simp [multFactors] at hr
    rcases hr with rfl | rfl <;> norm_num
  · refine ⟨by decide, fun r hr => ?_⟩
    simp [multFactors] at hr
    rcases hr with rfl | rfl <;> norm_num

private theorem list_prod_pos : ∀ {l : List ℕ}, (∀ x ∈ l, 0 < x) → 0 < l.prod
  | [], _ => by simp
  | x :: xs, h => by
    rw [List.prod_cons]
    exact Nat.mul_pos (h x List.mem_cons_self)
      (list_prod_pos fun y hy => h y (List.mem_cons_of_mem x hy))

/-- Soundness of a single Lucas ladder primality check for `p = mult * sub.prod + 1`
using `checkPrefixSuffix` over `multFactors mult ++ sub`. -/
theorem prime_of_ladder_step {mult fuel a : ℕ} {sub : List ℕ}
    (hmult : mult = 6 ∨ mult = 12 ∨ mult = 18)
    (hsub : ∀ r ∈ sub, Nat.Prime r)
    (hchk :
      let p := mult * sub.prod + 1
      let res := checkPrefixSuffix fuel p (a % p) (multFactors mult ++ sub)
      (res.1 && (res.2 == 1)) = true) :
    Nat.Prime (mult * sub.prod + 1) := by
  set p := mult * sub.prod + 1
  set fs := multFactors mult ++ sub
  have ⟨hmprod, hmprime⟩ := multFactors_spec hmult
  have hfs_prime : ∀ r ∈ fs, Nat.Prime r := by
    intro r hr
    rcases List.mem_append.mp hr with h1 | h2
    · exact hmprime r h1
    · exact hsub r h2
  have hsub_pos : 0 < sub.prod := list_prod_pos fun r hr => (hsub r hr).pos
  have hmult_ge : 6 ≤ mult := by rcases hmult with rfl | rfl | rfl <;> omega
  have hp2 : 2 ≤ p := by
    have : 6 * 1 ≤ mult * sub.prod := Nat.mul_le_mul hmult_ge hsub_pos
    omega
  have hfs_prod : fs.prod = p - 1 := by
    have h1 : fs.prod = mult * sub.prod := by
      rw [List.prod_append, hmprod]
    omega
  dsimp only at hchk
  rcases hres : checkPrefixSuffix fuel p (a % p) fs with ⟨okB, fullV⟩
  rw [hres] at hchk
  simp only [Bool.and_eq_true, beq_iff_eq] at hchk
  rcases hchk with ⟨rfl, rfl⟩
  have hres1 : checkPrefixSuffix fuel p ((a ^ 1) % p) fs = (true, 1) := by
    simpa [pow_one] using hres
  have ⟨_, hfull, hord⟩ := checkPrefixSuffix_sound fuel p a fs 1 1 hres1
  rw [one_mul, hfs_prod] at hfull
  apply prime_of_lucas_witnesses hp2
  intro q hq hqd
  have hqmem : q ∈ fs := mem_of_prime_dvd_list_prod hq hfs_prime (hfs_prod.symm ▸ hqd)
  rcases hord q hqmem with ⟨c, hqc, hac⟩
  rw [one_mul, hfs_prod] at hqc
  have hdiv : (p - 1) / q = c := by
    have hpm1_eq : p - 1 = c * q := by rw [← hqc, mul_comm]
    rw [hpm1_eq, Nat.mul_div_cancel c hq.pos]
  refine ⟨a, hfull.symm, ?_⟩
  rw [hdiv]
  exact hac

/-- Every prime in `ForcedCase1` is prime (directly from its inductive constructors). -/
theorem ForcedCase1.prime {p : ℕ} (hp : ForcedCase1 p) : Nat.Prime p := by
  cases hp with
  | step6 _ hpr => exact hpr
  | step12 _ hpr => exact hpr

/-- Every prime in `ForcedCase2` is prime (directly from its inductive constructors). -/
theorem ForcedCase2.prime {p : ℕ} (hp : ForcedCase2 p) : Nat.Prime p := by
  cases hp with
  | step6 _ hpr => exact hpr
  | step18 _ hpr => exact hpr

/-- Per-factor binary exponentiation fuel for the extended ladders.
The checker still requires each factor to be strictly below `2 ^ ladderFactorFuel`. -/
def ladderFactorFuel : ℕ := 2048

/-- Evaluate one `LadderStep` against seed `window` with allowed multipliers `{6, allowedMult2}`. -/
def evalStep (allowedMult2 : ℕ) (window : List ℕ) (st : LadderStep) : Option ℕ :=
  if (st.mult == 6) || (st.mult == allowedMult2) then
    let sub := maskSublist st.mask window
    let p := st.mult * sub.prod + 1
    let res := checkPrefixSuffix ladderFactorFuel p (st.witness % p) (multFactors st.mult ++ sub)
    if res.1 && (res.2 == 1) then
      some p
    else
      none
  else
    none

/-- Evaluate a layer of `LadderStep`s against a fixed 16-prime seed `window`. -/
def evalLayer (allowedMult2 : ℕ) (window : List ℕ) : List LadderStep → Option (List ℕ)
  | [] => some []
  | st :: sts =>
    match evalStep allowedMult2 window st, evalLayer allowedMult2 window sts with
    | some p, some ps => some (p :: ps)
    | _, _ => none

/-- Evaluate a multi-layer Lucas ladder, updating the 16-prime sliding window after each layer
and checking strict monotonicity of each seed window and of the final prime list. -/
def evalLadderAux (allowedMult2 : ℕ) : List ℕ → List (List LadderStep) → Option (List ℕ)
  | acc, [] =>
    if isStrictlyIncreasing acc then some acc else none
  | acc, layer :: layers =>
    let window := acc.drop (acc.length - 16)
    if isStrictlyIncreasing window then
      match evalLayer allowedMult2 window layer with
      | some newPs => evalLadderAux allowedMult2 (acc ++ newPs) layers
      | none => none
    else
      none

/-- Evaluate a multi-layer Lucas ladder starting from the empty prime accumulator. -/
def evalLadder (allowedMult2 : ℕ) (layers : List (List LadderStep)) : Option (List ℕ) :=
  evalLadderAux allowedMult2 [] layers

theorem evalStep_case1_sound {window : List ℕ} {st : LadderStep} {p : ℕ}
    (hwnd_nd : window.Nodup)
    (hwnd_f : ∀ q ∈ window, ForcedCase1 q)
    (heval : evalStep 12 window st = some p) :
    ForcedCase1 p := by
  unfold evalStep at heval
  cases hmb : ((st.mult == 6) || (st.mult == 12))
  · simp [hmb] at heval
  · simp only [hmb, ↓reduceIte] at heval
    set sub := maskSublist st.mask window
    set p0 := st.mult * sub.prod + 1
    set res := checkPrefixSuffix ladderFactorFuel p0 (st.witness % p0)
      (multFactors st.mult ++ sub)
    cases hchk : (res.1 && (res.2 == 1))
    · simp [hchk] at heval
    · simp only [hchk, ↓reduceIte, Option.some.injEq] at heval
      subst heval
      simp only [Bool.or_eq_true, beq_iff_eq] at hmb
      have hsub_nd : sub.Nodup := nodup_maskSublist hwnd_nd
      have hsub_f : ∀ q ∈ sub, ForcedCase1 q := fun q hq => hwnd_f q (mem_maskSublist hq)
      have hsub_pr : ∀ q ∈ sub, Nat.Prime q := fun q hq => (hsub_f q hq).prime
      have hmult3 : st.mult = 6 ∨ st.mult = 12 ∨ st.mult = 18 := by
        rcases hmb with h6 | h12
        · exact Or.inl h6
        · exact Or.inr (Or.inl h12)
      have hp_prime : Nat.Prime (st.mult * sub.prod + 1) :=
        prime_of_ladder_step hmult3 hsub_pr hchk
      have hprod_eq : (∏ q ∈ sub.toFinset, q) = sub.prod := prod_toFinset_eq_list_prod hsub_nd
      have hK_f : ∀ q ∈ sub.toFinset, ForcedCase1 q := fun q hq =>
        hsub_f q (List.mem_toFinset.mp hq)
      change ForcedCase1 (st.mult * sub.prod + 1)
      rcases hmb with h6 | h12
      · rw [h6, ← hprod_eq] at hp_prime ⊢
        exact ForcedCase1.step6 hK_f hp_prime
      · rw [h12, ← hprod_eq] at hp_prime ⊢
        exact ForcedCase1.step12 hK_f hp_prime

theorem evalStep_case2_sound {window : List ℕ} {st : LadderStep} {p : ℕ}
    (hwnd_nd : window.Nodup)
    (hwnd_f : ∀ q ∈ window, ForcedCase2 q)
    (heval : evalStep 18 window st = some p) :
    ForcedCase2 p := by
  unfold evalStep at heval
  cases hmb : ((st.mult == 6) || (st.mult == 18))
  · simp [hmb] at heval
  · simp only [hmb, ↓reduceIte] at heval
    set sub := maskSublist st.mask window
    set p0 := st.mult * sub.prod + 1
    set res := checkPrefixSuffix ladderFactorFuel p0 (st.witness % p0)
      (multFactors st.mult ++ sub)
    cases hchk : (res.1 && (res.2 == 1))
    · simp [hchk] at heval
    · simp only [hchk, ↓reduceIte, Option.some.injEq] at heval
      subst heval
      simp only [Bool.or_eq_true, beq_iff_eq] at hmb
      have hsub_nd : sub.Nodup := nodup_maskSublist hwnd_nd
      have hsub_f : ∀ q ∈ sub, ForcedCase2 q := fun q hq => hwnd_f q (mem_maskSublist hq)
      have hsub_pr : ∀ q ∈ sub, Nat.Prime q := fun q hq => (hsub_f q hq).prime
      have hmult3 : st.mult = 6 ∨ st.mult = 12 ∨ st.mult = 18 := by
        rcases hmb with h6 | h18
        · exact Or.inl h6
        · exact Or.inr (Or.inr h18)
      have hp_prime : Nat.Prime (st.mult * sub.prod + 1) :=
        prime_of_ladder_step hmult3 hsub_pr hchk
      have hprod_eq : (∏ q ∈ sub.toFinset, q) = sub.prod := prod_toFinset_eq_list_prod hsub_nd
      have hK_f : ∀ q ∈ sub.toFinset, ForcedCase2 q := fun q hq =>
        hsub_f q (List.mem_toFinset.mp hq)
      change ForcedCase2 (st.mult * sub.prod + 1)
      rcases hmb with h6 | h18
      · rw [h6, ← hprod_eq] at hp_prime ⊢
        exact ForcedCase2.step6 hK_f hp_prime
      · rw [h18, ← hprod_eq] at hp_prime ⊢
        exact ForcedCase2.step18 hK_f hp_prime

private theorem evalLayer_case1_sound {window : List ℕ}
    (hwnd_nd : window.Nodup) (hwnd_f : ∀ q ∈ window, ForcedCase1 q) :
    ∀ {layer : List LadderStep} {ps : List ℕ},
      evalLayer 12 window layer = some ps → ∀ p ∈ ps, ForcedCase1 p
  | [], ps, h => by
    simp [evalLayer] at h
    subst h
    simp
  | st :: sts, ps, h => by
    unfold evalLayer at h
    cases hs : evalStep 12 window st with
    | none => simp [hs] at h
    | some p0 =>
      cases hls : evalLayer 12 window sts with
      | none => simp [hs, hls] at h
      | some ps0 =>
        simp [hs, hls] at h
        subst h
        intro p hp
        rcases List.mem_cons.mp hp with rfl | hmem
        · exact evalStep_case1_sound hwnd_nd hwnd_f hs
        · exact evalLayer_case1_sound hwnd_nd hwnd_f hls p hmem

private theorem evalLayer_case2_sound {window : List ℕ}
    (hwnd_nd : window.Nodup) (hwnd_f : ∀ q ∈ window, ForcedCase2 q) :
    ∀ {layer : List LadderStep} {ps : List ℕ},
      evalLayer 18 window layer = some ps → ∀ p ∈ ps, ForcedCase2 p
  | [], ps, h => by
    simp [evalLayer] at h
    subst h
    simp
  | st :: sts, ps, h => by
    unfold evalLayer at h
    cases hs : evalStep 18 window st with
    | none => simp [hs] at h
    | some p0 =>
      cases hls : evalLayer 18 window sts with
      | none => simp [hs, hls] at h
      | some ps0 =>
        simp [hs, hls] at h
        subst h
        intro p hp
        rcases List.mem_cons.mp hp with rfl | hmem
        · exact evalStep_case2_sound hwnd_nd hwnd_f hs
        · exact evalLayer_case2_sound hwnd_nd hwnd_f hls p hmem

private theorem evalLadderAux_case1_sound :
    ∀ {layers : List (List LadderStep)} {acc ps : List ℕ},
      (∀ q ∈ acc, ForcedCase1 q) →
      evalLadderAux 12 acc layers = some ps →
      ps.Nodup ∧ ∀ p ∈ ps, ForcedCase1 p
  | [], acc, ps, hacc, h => by
    unfold evalLadderAux at h
    split_ifs at h with hinc
    · simp only [Option.some.injEq] at h
      subst h
      exact ⟨nodup_of_isStrictlyIncreasing hinc, hacc⟩
  | layer :: layers, acc, ps, hacc, h => by
    unfold evalLadderAux at h
    dsimp only at h
    split_ifs at h with hinc
    · cases hly : evalLayer 12 (acc.drop (acc.length - 16)) layer with
      | none => simp [hly] at h
      | some newPs =>
        rw [hly] at h
        have hwnd_nd := nodup_of_isStrictlyIncreasing hinc
        have hwnd_f : ∀ q ∈ acc.drop (acc.length - 16), ForcedCase1 q := fun q hq =>
          hacc q (List.mem_of_mem_drop hq)
        have hnew_f := evalLayer_case1_sound hwnd_nd hwnd_f hly
        refine evalLadderAux_case1_sound (fun q hq => ?_) h
        rcases List.mem_append.mp hq with h1 | h2
        · exact hacc q h1
        · exact hnew_f q h2

private theorem evalLadderAux_case2_sound :
    ∀ {layers : List (List LadderStep)} {acc ps : List ℕ},
      (∀ q ∈ acc, ForcedCase2 q) →
      evalLadderAux 18 acc layers = some ps →
      ps.Nodup ∧ ∀ p ∈ ps, ForcedCase2 p
  | [], acc, ps, hacc, h => by
    unfold evalLadderAux at h
    split_ifs at h with hinc
    · simp only [Option.some.injEq] at h
      subst h
      exact ⟨nodup_of_isStrictlyIncreasing hinc, hacc⟩
  | layer :: layers, acc, ps, hacc, h => by
    unfold evalLadderAux at h
    dsimp only at h
    split_ifs at h with hinc
    · cases hly : evalLayer 18 (acc.drop (acc.length - 16)) layer with
      | none => simp [hly] at h
      | some newPs =>
        rw [hly] at h
        have hwnd_nd := nodup_of_isStrictlyIncreasing hinc
        have hwnd_f : ∀ q ∈ acc.drop (acc.length - 16), ForcedCase2 q := fun q hq =>
          hacc q (List.mem_of_mem_drop hq)
        have hnew_f := evalLayer_case2_sound hwnd_nd hwnd_f hly
        refine evalLadderAux_case2_sound (fun q hq => ?_) h
        rcases List.mem_append.mp hq with h1 | h2
        · exact hacc q h1
        · exact hnew_f q h2

/-- Soundness of `evalLadder 12`: produces a duplicate-free list of `ForcedCase1` primes. -/
theorem evalLadder_case1_sound {layers : List (List LadderStep)} {ps : List ℕ}
    (h : evalLadder 12 layers = some ps) :
    ps.Nodup ∧ ∀ p ∈ ps, ForcedCase1 p :=
  evalLadderAux_case1_sound (by simp) h

/-- Soundness of `evalLadder 18`: produces a duplicate-free list of `ForcedCase2` primes. -/
theorem evalLadder_case2_sound {layers : List (List LadderStep)} {ps : List ℕ}
    (h : evalLadder 18 layers = some ps) :
    ps.Nodup ∧ ∀ p ∈ ps, ForcedCase2 p :=
  evalLadderAux_case2_sound (by simp) h

/-! ## Chunk Slicing & Bit-Sum Certificate Construction -/

/-- Partition `ps` into chunks according to `(count, bitBound)` pairs `specs`. -/
def splitChunks : List (ℕ × ℕ) → List ℕ → Option (List (List ℕ × ℕ))
  | [], [] => some []
  | [], _ :: _ => none
  | (cnt, bc) :: specs, ps =>
    if Nat.ble cnt ps.length then
      match splitChunks specs (ps.drop cnt) with
      | some cs => some ((ps.take cnt, bc) :: cs)
      | none => none
    else
      none

/-- Pure-`Bool` check that `2 ^ bc ≤ (c.prod) ^ 2` for every `(c, bc) ∈ cs`. -/
def checkChunks : List (List ℕ × ℕ) → Bool
  | [] => true
  | (c, bc) :: cs => Nat.ble (2 ^ bc) (c.prod ^ 2) && checkChunks cs

/-- End-to-end pure-`Bool` Case I / Case II ladder & bit-sum verifier. -/
def checkCaseLadder (allowedMult2 b0 p10 q10 targetDigits : ℕ)
    (layers : List (List LadderStep)) (specs : List (ℕ × ℕ)) : Bool :=
  Nat.ble 1 q10 &&
  Nat.ble 1 targetDigits &&
  Nat.ble (10 ^ p10 + 1) (2 ^ q10) &&
  match evalLadder allowedMult2 layers with
  | none => false
  | some ps =>
    match splitChunks specs ps with
    | none => false
    | some cs =>
      checkChunks cs &&
      Nat.ble targetDigits (p10 * (b0 + (cs.map Prod.snd).sum) / q10)

theorem splitChunks_flatten :
    ∀ {specs : List (ℕ × ℕ)} {ps : List ℕ} {cs : List (List ℕ × ℕ)},
      splitChunks specs ps = some cs → (cs.map Prod.fst).flatten = ps
  | [], [], cs, h => by
    simp [splitChunks] at h
    subst h
    rfl
  | [], _ :: _, _, h => by simp [splitChunks] at h
  | (cnt, bc) :: specs, ps, cs, h => by
    unfold splitChunks at h
    cases hlen : Nat.ble cnt ps.length
    · simp [hlen] at h
    · simp only [hlen, ↓reduceIte] at h
      cases hrest : splitChunks specs (ps.drop cnt) with
      | none => simp [hrest] at h
      | some cs' =>
        simp [hrest] at h
        subst h
        simp only [List.map_cons, List.flatten_cons]
        rw [splitChunks_flatten hrest, List.take_append_drop]

private theorem mem_flatten_of_fin_get {cs : List (List ℕ × ℕ)} (i : Fin cs.length)
    {x : ℕ} (hx : x ∈ (cs[i.val]).1) :
    x ∈ (cs.map Prod.fst).flatten := by
  induction cs with
  | nil => exact Fin.elim0 i
  | cons hd tl ih =>
    rcases i with ⟨_ | j, hj⟩
    · simp only [List.getElem_cons_zero, List.map_cons, List.flatten_cons] at hx ⊢
      exact List.mem_append_left _ hx
    · simp only [List.getElem_cons_succ, List.map_cons, List.flatten_cons] at hx ⊢
      exact List.mem_append_right _ (ih ⟨j, Nat.lt_of_succ_lt_succ hj⟩ hx)

private theorem nodup_and_disjoint_of_flatten_nodup :
    ∀ {cs : List (List ℕ × ℕ)},
      (cs.map Prod.fst).flatten.Nodup →
      (∀ i : Fin cs.length, (cs[i.val]).1.Nodup) ∧
        (∀ i j : Fin cs.length, i ≠ j →
          Disjoint (cs[i.val]).1.toFinset (cs[j.val]).1.toFinset)
  | [], _ => ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  | (c0, b0) :: tl, hnd => by
    simp only [List.map_cons, List.flatten_cons] at hnd
    have hnd_c0 : c0.Nodup := hnd.sublist (List.sublist_append_left c0 _)
    have hnd_tl : (tl.map Prod.fst).flatten.Nodup :=
      hnd.sublist (List.sublist_append_right c0 _)
    have hdisj_head : ∀ x ∈ c0, x ∉ (tl.map Prod.fst).flatten :=
      fun x hx0 hxtl => (List.nodup_append.mp hnd).2.2 x hx0 x hxtl rfl
    have ⟨ih_nd, ih_disj⟩ := nodup_and_disjoint_of_flatten_nodup hnd_tl
    refine ⟨?_, ?_⟩
    · intro i
      rcases i with ⟨_ | i', hi'⟩
      · exact hnd_c0
      · exact ih_nd ⟨i', Nat.lt_of_succ_lt_succ hi'⟩
    · intro i j hij
      rcases i with ⟨_ | i', hi'⟩ <;> rcases j with ⟨_ | j', hj'⟩
      · exact absurd (Fin.ext rfl) hij
      · rw [Finset.disjoint_left]
        intro x hx0 hxj
        simp only [List.getElem_cons_zero, List.mem_toFinset] at hx0
        simp only [List.getElem_cons_succ, List.mem_toFinset] at hxj
        exact hdisj_head x hx0 (mem_flatten_of_fin_get ⟨j', Nat.lt_of_succ_lt_succ hj'⟩ hxj)
      · rw [Finset.disjoint_right]
        intro x hx0 hxi
        simp only [List.getElem_cons_zero, List.mem_toFinset] at hx0
        simp only [List.getElem_cons_succ, List.mem_toFinset] at hxi
        exact hdisj_head x hx0 (mem_flatten_of_fin_get ⟨i', Nat.lt_of_succ_lt_succ hi'⟩ hxi)
      · have hij' : (⟨i', Nat.lt_of_succ_lt_succ hi'⟩ : Fin tl.length) ≠
            ⟨j', Nat.lt_of_succ_lt_succ hj'⟩ := by
          intro heq
          apply hij
          exact Fin.ext (by simpa using congrArg Fin.val heq)
        exact ih_disj _ _ hij'

private theorem checkChunks_get :
    ∀ {cs : List (List ℕ × ℕ)},
      checkChunks cs = true →
      ∀ i : Fin cs.length, 2 ^ (cs[i.val]).2 ≤ ((cs[i.val]).1.prod) ^ 2
  | [], _, i => Fin.elim0 i
  | (c0, b0) :: tl, h, i => by
    simp only [checkChunks, Bool.and_eq_true, Nat.ble_eq] at h
    rcases i with ⟨_ | j, hj⟩
    · exact h.1
    · exact checkChunks_get h.2 ⟨j, Nat.lt_of_succ_lt_succ hj⟩

private theorem fin_sum_snd_eq_list_sum :
    ∀ (cs : List (List ℕ × ℕ)),
      (∑ i : Fin cs.length, (cs[i.val]).2) = (cs.map Prod.snd).sum
  | [] => by simp
  | (c0, b0) :: tl => by
    change (∑ i : Fin (tl.length + 1), (((c0, b0) :: tl)[i.val]).2) = _
    rw [Fin.sum_univ_succ, List.map_cons, List.sum_cons]
    simp only [Fin.val_zero, List.getElem_cons_zero, Fin.val_succ, List.getElem_cons_succ]
    rw [fin_sum_snd_eq_list_sum tl]

/-- Existence of a valid `Case1Certificate` with `targetDigits ≤ cert.digits` from a verified
Case I ladder `checkCaseLadder 12 ... = true`. (Proof-irrelevant `Prop` avoids re-evaluating
`evalLadder` during downstream elaboration.) -/
theorem exists_case1Certificate_of_ladder {b0 p10 q10 targetDigits : ℕ}
    {layers : List (List LadderStep)} {specs : List (ℕ × ℕ)}
    (hb0 : 2 ^ b0 ≤ 4 * 9)
    (hcheck : checkCaseLadder 12 b0 p10 q10 targetDigits layers specs = true) :
    ∃ cert : Case1Certificate, targetDigits ≤ cert.digits := by
  unfold checkCaseLadder at hcheck
  simp only [Bool.and_eq_true, Nat.ble_eq] at hcheck
  rcases hcheck with ⟨⟨⟨hq10, _⟩, hlog⟩, hrest⟩
  cases hev : evalLadder 12 layers with
  | none => rw [hev] at hrest; simp at hrest
  | some ps =>
    rw [hev] at hrest
    dsimp only at hrest
    cases hsp : splitChunks specs ps with
    | none => rw [hsp] at hrest; simp at hrest
    | some cs =>
      rw [hsp] at hrest
      dsimp only at hrest
      simp only [Bool.and_eq_true, Nat.ble_eq] at hrest
      rcases hrest with ⟨hchk, hdig⟩
      have ⟨hps_nd, hps_f⟩ := evalLadder_case1_sound hev
      have hflat := splitChunks_flatten hsp
      have hflat_nd : (cs.map Prod.fst).flatten.Nodup := by rwa [hflat]
      have ⟨hcs_nd, hcs_disj⟩ := nodup_and_disjoint_of_flatten_nodup hflat_nd
      refine ⟨{
        ι := Fin cs.length
        chunks := Finset.univ
        chunkPrimes := fun i => (cs[i.val]).1.toFinset
        pairwiseDisjoint := fun i _ j _ hij => hcs_disj i j hij
        allForced := fun i _ p hp => by
          have hmem : p ∈ (cs.map Prod.fst).flatten :=
            mem_flatten_of_fin_get i (List.mem_toFinset.mp hp)
          rw [hflat] at hmem
          exact hps_f p hmem
        b0 := b0
        hb0 := hb0
        bc := fun i => (cs[i.val]).2
        hbc := fun i _ => by
          rw [prod_toFinset_eq_list_prod (hcs_nd i)]
          exact checkChunks_get hchk i
        p10 := p10
        q10 := q10
        hq10 := hq10
        hlog := by omega
      }, ?_⟩
      unfold Case1Certificate.digits
      dsimp only
      rw [fin_sum_snd_eq_list_sum cs]
      exact hdig

/-- Existence of a valid `Case2Certificate` with `targetDigits ≤ cert.digits` from a verified
Case II ladder `checkCaseLadder 18 ... = true`. -/
theorem exists_case2Certificate_of_ladder {b0 p10 q10 targetDigits : ℕ}
    {layers : List (List LadderStep)} {specs : List (ℕ × ℕ)}
    (hb0 : 2 ^ b0 ≤ 4 * 27)
    (hcheck : checkCaseLadder 18 b0 p10 q10 targetDigits layers specs = true) :
    ∃ cert : Case2Certificate, targetDigits ≤ cert.digits := by
  unfold checkCaseLadder at hcheck
  simp only [Bool.and_eq_true, Nat.ble_eq] at hcheck
  rcases hcheck with ⟨⟨⟨hq10, _⟩, hlog⟩, hrest⟩
  cases hev : evalLadder 18 layers with
  | none => rw [hev] at hrest; simp at hrest
  | some ps =>
    rw [hev] at hrest
    dsimp only at hrest
    cases hsp : splitChunks specs ps with
    | none => rw [hsp] at hrest; simp at hrest
    | some cs =>
      rw [hsp] at hrest
      dsimp only at hrest
      simp only [Bool.and_eq_true, Nat.ble_eq] at hrest
      rcases hrest with ⟨hchk, hdig⟩
      have ⟨hps_nd, hps_f⟩ := evalLadder_case2_sound hev
      have hflat := splitChunks_flatten hsp
      have hflat_nd : (cs.map Prod.fst).flatten.Nodup := by rwa [hflat]
      have ⟨hcs_nd, hcs_disj⟩ := nodup_and_disjoint_of_flatten_nodup hflat_nd
      refine ⟨{
        ι := Fin cs.length
        chunks := Finset.univ
        chunkPrimes := fun i => (cs[i.val]).1.toFinset
        pairwiseDisjoint := fun i _ j _ hij => hcs_disj i j hij
        allForced := fun i _ p hp => by
          have hmem : p ∈ (cs.map Prod.fst).flatten :=
            mem_flatten_of_fin_get i (List.mem_toFinset.mp hp)
          rw [hflat] at hmem
          exact hps_f p hmem
        b0 := b0
        hb0 := hb0
        bc := fun i => (cs[i.val]).2
        hbc := fun i _ => by
          rw [prod_toFinset_eq_list_prod (hcs_nd i)]
          exact checkChunks_get hchk i
        p10 := p10
        q10 := q10
        hq10 := hq10
        hlog := by omega
      }, ?_⟩
      unfold Case2Certificate.digits
      dsimp only
      rw [fin_sum_snd_eq_list_sum cs]
      exact hdig

/-! ## Unconditional 161-Prime `10 ^ 10,117 < x` Pure-Kernel Certificate Data -/

/-- 6-layer Case I bitmask Lucas ladder (81 primes up to 469 bits, 34,024 total square-product
bits, 10,240 base-10 digits via `10 ^ 31 < 2 ^ 103`). -/
def case1Layers10000 : List (List LadderStep) :=
  [
    [⟨6, 0, 3⟩, ⟨12, 0, 2⟩],
    [⟨6, 1, 3⟩, ⟨6, 2, 3⟩, ⟨12, 2, 5⟩, ⟨6, 3, 2⟩],
    [⟨12, 3, 5⟩, ⟨6, 9, 6⟩, ⟨12, 5, 2⟩, ⟨6, 10, 3⟩, ⟨12, 9, 2⟩, ⟨12, 6, 2⟩, ⟨6, 20, 2⟩,
     ⟨6, 34, 7⟩],
    [⟨6, 2208, 3⟩, ⟨6, 704, 3⟩, ⟨6, 12290, 3⟩, ⟨6, 10248, 3⟩, ⟨6, 2240, 2⟩, ⟨12, 10244, 2⟩,
     ⟨6, 8288, 3⟩, ⟨6, 6160, 2⟩, ⟨12, 704, 2⟩, ⟨12, 2240, 6⟩, ⟨12, 3104, 2⟩, ⟨12, 1344, 5⟩,
     ⟨6, 4384, 3⟩, ⟨6, 2432, 3⟩, ⟨12, 1600, 5⟩, ⟨6, 9248, 3⟩],
    [⟨12, 16401, 2⟩, ⟨12, 532, 7⟩, ⟨12, 1044, 2⟩, ⟨6, 1544, 10⟩, ⟨12, 2082, 2⟩,
     ⟨12, 1072, 2⟩, ⟨12, 8202, 7⟩, ⟨6, 9220, 6⟩, ⟨12, 8258, 2⟩, ⟨12, 416, 2⟩, ⟨6, 5136, 6⟩,
     ⟨12, 4144, 2⟩, ⟨12, 16420, 2⟩, ⟨6, 2816, 3⟩, ⟨6, 32898, 3⟩, ⟨6, 32928, 3⟩],
    [⟨6, 545, 3⟩, ⟨12, 56, 2⟩, ⟨6, 336, 3⟩, ⟨6, 352, 3⟩, ⟨12, 1030, 6⟩, ⟨6, 12296, 6⟩,
     ⟨6, 16641, 2⟩, ⟨12, 578, 2⟩, ⟨12, 388, 2⟩, ⟨6, 6656, 3⟩, ⟨6, 24608, 3⟩, ⟨12, 8708, 2⟩,
     ⟨12, 9232, 6⟩, ⟨12, 18440, 2⟩, ⟨12, 40968, 2⟩, ⟨12, 16768, 2⟩, ⟨12, 25088, 2⟩,
     ⟨6, 531, 3⟩, ⟨6, 402, 2⟩, ⟨6, 1556, 2⟩, ⟨12, 1062, 6⟩, ⟨6, 10258, 2⟩, ⟨6, 9252, 6⟩,
     ⟨6, 708, 2⟩, ⟨12, 8234, 2⟩, ⟨6, 720, 2⟩, ⟨6, 32901, 6⟩, ⟨6, 32908, 2⟩, ⟨6, 16664, 3⟩,
     ⟨6, 6658, 3⟩, ⟨12, 2186, 10⟩, ⟨12, 1289, 2⟩, ⟨6, 8592, 5⟩, ⟨12, 3096, 2⟩, ⟨12, 5154, 6⟩]
  ]

/-- 11-chunk bit-length specification for `case1Layers10000`. -/
def case1Chunks10000 : List (ℕ × ℕ) :=
  [(8, 112), (8, 307), (8, 598), (8, 928), (8, 1858), (8, 2805),
   (8, 5629), (8, 5878), (8, 7480), (8, 7488), (1, 936)]

/-- 6-layer Case II bitmask Lucas ladder (80 primes up to 470 bits, 33,616 total square-product
bits, 10,117 base-10 digits via `10 ^ 31 < 2 ^ 103`). -/
def case2Layers10000 : List (List LadderStep) :=
  [
    [⟨6, 0, 3⟩, ⟨18, 0, 2⟩],
    [⟨6, 1, 3⟩, ⟨18, 1, 3⟩],
    [⟨18, 8, 19⟩, ⟨6, 6, 3⟩, ⟨18, 5, 3⟩, ⟨6, 10, 3⟩, ⟨18, 12, 2⟩, ⟨6, 11, 2⟩, ⟨18, 11, 3⟩,
     ⟨18, 13, 5⟩],
    [⟨18, 266, 3⟩, ⟨18, 1033, 13⟩, ⟨6, 162, 3⟩, ⟨6, 640, 3⟩, ⟨6, 578, 2⟩, ⟨18, 545, 3⟩,
     ⟨6, 324, 2⟩, ⟨6, 1280, 5⟩, ⟨18, 200, 3⟩, ⟨6, 2066, 5⟩, ⟨6, 1153, 5⟩, ⟨6, 2304, 6⟩,
     ⟨6, 2068, 5⟩, ⟨6, 2177, 3⟩, ⟨18, 2113, 3⟩, ⟨18, 296, 3⟩, ⟨18, 1060, 3⟩, ⟨18, 176, 6⟩],
    [⟨6, 9218, 5⟩, ⟨6, 1096, 2⟩, ⟨6, 2084, 3⟩, ⟨6, 1284, 2⟩, ⟨6, 33281, 2⟩, ⟨18, 16897, 5⟩,
     ⟨6, 2144, 2⟩, ⟨6, 17412, 3⟩, ⟨18, 656, 3⟩, ⟨18, 4144, 3⟩, ⟨6, 16544, 2⟩,
     ⟨18, 1216, 3⟩, ⟨18, 16648, 3⟩, ⟨18, 4288, 6⟩, ⟨18, 4416, 3⟩, ⟨6, 18448, 2⟩],
    [⟨6, 35, 3⟩, ⟨6, 76, 3⟩, ⟨18, 14, 3⟩, ⟨6, 8202, 2⟩, ⟨6, 1060, 2⟩, ⟨6, 388, 2⟩,
     ⟨18, 193, 3⟩, ⟨6, 8321, 2⟩, ⟨6, 3074, 2⟩, ⟨6, 34817, 2⟩, ⟨18, 8708, 3⟩, ⟨18, 1296, 3⟩,
     ⟨18, 36866, 3⟩, ⟨18, 3088, 3⟩, ⟨6, 9728, 3⟩, ⟨6, 16409, 3⟩, ⟨6, 16410, 6⟩,
     ⟨6, 16426, 3⟩, ⟨18, 284, 2⟩, ⟨18, 2089, 3⟩, ⟨18, 550, 2⟩, ⟨6, 2148, 11⟩,
     ⟨18, 2118, 5⟩, ⟨6, 20492, 3⟩, ⟨6, 786, 6⟩, ⟨6, 40965, 3⟩, ⟨18, 4229, 2⟩,
     ⟨6, 2242, 15⟩, ⟨6, 2370, 3⟩, ⟨18, 16518, 2⟩, ⟨18, 16522, 2⟩, ⟨18, 785, 5⟩,
     ⟨6, 34881, 3⟩, ⟨18, 12305, 2⟩]
  ]

/-- 10-chunk bit-length specification for `case2Layers10000`. -/
def case2Chunks10000 : List (ℕ × ℕ) :=
  [(8, 138), (8, 401), (8, 593), (8, 932), (8, 1855),
   (8, 2800), (8, 5610), (8, 6331), (8, 7462), (8, 7488)]

section KernelEval

set_option exponentiation.threshold 16384
set_option maxRecDepth 100000

/-- Pure-kernel evaluation of the 81-prime Case I ladder (`10,240` digits). -/
theorem check_case1_10240 :
    checkCaseLadder 12 5 31 103 10240 case1Layers10000 case1Chunks10000 = true := by
  decide

/-- Pure-kernel evaluation of the 80-prime Case II ladder (`10,117` digits). -/
theorem check_case2_10117 :
    checkCaseLadder 18 6 31 103 10117 case2Layers10000 case2Chunks10000 = true := by
  decide

end KernelEval

/-- Existence of a multi-chunk `Case1Certificate` with `10240 ≤ cert.digits`. -/
theorem exists_masaiValetteCase1Cert :
    ∃ cert : Case1Certificate, 10240 ≤ cert.digits :=
  exists_case1Certificate_of_ladder (by decide : 2 ^ 5 ≤ 4 * 9) check_case1_10240

/-- Existence of a multi-chunk `Case2Certificate` with `10117 ≤ cert.digits`. -/
theorem exists_masaiValetteCase2Cert :
    ∃ cert : Case2Certificate, 10117 ≤ cert.digits :=
  exists_case2Certificate_of_ladder (by decide : 2 ^ 6 ≤ 4 * 27) check_case2_10117

/-- Verified multi-chunk Case I certificate achieving `10,240` digits. -/
noncomputable def masaiValetteCase1Cert : Case1Certificate :=
  Classical.choose exists_masaiValetteCase1Cert

theorem masaiValetteCase1Cert_digits_ge : 10240 ≤ masaiValetteCase1Cert.digits :=
  Classical.choose_spec exists_masaiValetteCase1Cert

/-- Verified multi-chunk Case II certificate achieving `10,117` digits. -/
noncomputable def masaiValetteCase2Cert : Case2Certificate :=
  Classical.choose exists_masaiValetteCase2Cert

theorem masaiValetteCase2Cert_digits_ge : 10117 ≤ masaiValetteCase2Cert.digits :=
  Classical.choose_spec exists_masaiValetteCase2Cert

/-- Concrete 161-prime `CarmichaelBoundCertificate` unconditionally verified in the Lean 4
kernel (`digits ≥ 10,117`), surpassing both Klee (1947, `10 ^ 400`) and Masai & Valette
(1982, `10 ^ 10,000`). -/
noncomputable def masaiValette1982Certificate : CarmichaelBoundCertificate where
  case1 := masaiValetteCase1Cert
  case2 := masaiValetteCase2Cert

theorem masaiValette1982Certificate_digits_ge :
    10117 ≤ masaiValette1982Certificate.digits := by
  unfold CarmichaelBoundCertificate.digits masaiValette1982Certificate
  exact le_min (le_trans (by decide : 10117 ≤ 10240) masaiValetteCase1Cert_digits_ge)
    masaiValetteCase2Cert_digits_ge

private theorem ten_pow_le_ten_pow {m n : ℕ} (h : m ≤ n) : (10 : ℕ) ^ m ≤ (10 : ℕ) ^ n :=
  Nat.pow_le_pow_right (by decide : 0 < 10) h

/-- Unconditional Case I bound (`¬ 27 ∣ x`): `10 ^ 10240 < x`. -/
theorem carmichael_case1_gt_10_pow_10240 {x : ℕ}
    (hx : IsCarmichaelCounterexample x) (h27 : ¬ 27 ∣ x) :
    10 ^ 10240 < x := by
  rcases exists_masaiValetteCase1Cert with ⟨cert, hge⟩
  have hD : 0 < cert.digits := lt_of_lt_of_le (by decide : 0 < 10240) hge
  have hS : ∀ p ∈ cert.chunks.biUnion cert.chunkPrimes,
      Nat.Prime p ∧ 5 ≤ p ∧ p ^ 2 ∣ x := by
    intro p hp
    rcases Finset.mem_biUnion.mp hp with ⟨c, hc, hpc⟩
    exact forcedCase1_sound hx h27 (cert.allForced c hc p hpc)
  have hdvd : (4 * 9) * (∏ c ∈ cert.chunks,
      (∏ p ∈ cert.chunkPrimes c, p) ^ 2) ∣ x := by
    rw [prod_chunk_sq_eq_biUnion cert.chunks cert.chunkPrimes cert.pairwiseDisjoint]
    exact base_mul_prod_sq_dvd_case1 hx _ hS
  exact lt_of_le_of_lt (ten_pow_le_ten_pow hge)
    (digit_bound_strict_of_bit_sum hx.1 hdvd cert.hb0 cert.hbc cert.hq10 cert.hlog hD)

/-- Unconditional Case II bound (`27 ∣ x`): `10 ^ 10117 < x`. -/
theorem carmichael_case2_gt_10_pow_10117 {x : ℕ}
    (hx : IsCarmichaelCounterexample x) (h27 : 27 ∣ x) :
    10 ^ 10117 < x := by
  rcases exists_masaiValetteCase2Cert with ⟨cert, hge⟩
  have hD : 0 < cert.digits := lt_of_lt_of_le (by decide : 0 < 10117) hge
  have hS : ∀ p ∈ cert.chunks.biUnion cert.chunkPrimes,
      Nat.Prime p ∧ 5 ≤ p ∧ p ^ 2 ∣ x := by
    intro p hp
    rcases Finset.mem_biUnion.mp hp with ⟨c, hc, hpc⟩
    exact forcedCase2_sound hx h27 (cert.allForced c hc p hpc)
  have hdvd : (4 * 27) * (∏ c ∈ cert.chunks,
      (∏ p ∈ cert.chunkPrimes c, p) ^ 2) ∣ x := by
    rw [prod_chunk_sq_eq_biUnion cert.chunks cert.chunkPrimes cert.pairwiseDisjoint]
    exact base_mul_prod_sq_dvd_case2 hx h27 _ hS
  exact lt_of_le_of_lt (ten_pow_le_ten_pow hge)
    (digit_bound_strict_of_bit_sum hx.1 hdvd cert.hb0 cert.hbc cert.hq10 cert.hlog hD)

/-- **Unconditional 10,117-digit Carmichael lower bound** (`10 ^ 10117 < x`), proved directly
inside the Lean 4 kernel via `carmichael_bound_strict_from_certificate` with zero `compiler evaluation`. -/
theorem carmichael_counterexample_gt_10_pow_10117 {x : ℕ}
    (hx : IsCarmichaelCounterexample x) :
    10 ^ 10117 < x := by
  have hge := masaiValette1982Certificate_digits_ge
  have hpos : 0 < masaiValette1982Certificate.digits :=
    lt_of_lt_of_le (by decide : 0 < 10117) hge
  exact lt_of_le_of_lt (ten_pow_le_ten_pow hge)
    (carmichael_bound_strict_from_certificate masaiValette1982Certificate hpos hx)

/-- **Unconditional `10 ^ 10,000 < x` lower bound** (Masai & Valette 1982 milestone, proved
unconditionally in the Lean 4 kernel with zero `compiler evaluation`). -/
theorem carmichael_counterexample_gt_10_pow_10000 {x : ℕ}
    (hx : IsCarmichaelCounterexample x) :
    10 ^ 10000 < x :=
  lt_of_le_of_lt (ten_pow_le_ten_pow (by decide : 10000 ≤ 10117))
    (carmichael_counterexample_gt_10_pow_10117 hx)

/-- **Unconditional `10 ^ 1,000 < x` lower bound** (`2.5×` Klee 1947's digit bound). -/
theorem carmichael_counterexample_gt_10_pow_1000 {x : ℕ}
    (hx : IsCarmichaelCounterexample x) :
    10 ^ 1000 < x :=
  lt_of_le_of_lt (ten_pow_le_ten_pow (by decide : 1000 ≤ 10117))
    (carmichael_counterexample_gt_10_pow_10117 hx)

/-- **Unconditional Klee (1947) `10 ^ 400 < x` lower bound**. -/
theorem carmichael_counterexample_gt_10_pow_400 {x : ℕ}
    (hx : IsCarmichaelCounterexample x) :
    10 ^ 400 < x :=
  lt_of_le_of_lt (ten_pow_le_ten_pow (by decide : 400 ≤ 10117))
    (carmichael_counterexample_gt_10_pow_10117 hx)

end CarmichaelTotient

end TreeAndKleeBounds

namespace CarmichaelTotient.Batch45

private def newLayers1 : List (List LadderStep) := [
  [⟨12, 34816, 2⟩, ⟨6, 164, 3⟩, ⟨12, 2082, 6⟩, ⟨6, 1856, 17⟩, ⟨12, 4355, 2⟩, ⟨12, 2124, 2⟩],
  [⟨6, 2308, 3⟩, ⟨6, 16640, 3⟩, ⟨12, 2688, 5⟩, ⟨12, 1553, 5⟩, ⟨12, 16644, 2⟩, ⟨12, 5636, 2⟩]]

private def newChunks1 : List (ℕ × ℕ) := [(6, 18751), (6, 30969)]

private def newLayers2 : List (List LadderStep) := [
  [⟨6, 9, 5⟩, ⟨6, 262, 10⟩, ⟨6, 4129, 3⟩, ⟨6, 24640, 2⟩, ⟨18, 34817, 3⟩, ⟨6, 2089, 6⟩],
  [⟨18, 1537, 3⟩, ⟨18, 197, 2⟩, ⟨6, 1289, 3⟩, ⟨18, 2177, 5⟩, ⟨18, 4228, 6⟩, ⟨18, 4264, 3⟩]]

private def newChunks2 : List (ℕ × ℕ) := [(6, 16842), (6, 27167)]

set_option exponentiation.threshold 65536 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem extended_case1 :
    checkCaseLadder 12 5 31 103 25204 (case1Layers10000 ++ newLayers1)
      (case1Chunks10000 ++ newChunks1) = true := by
  decide +kernel

set_option exponentiation.threshold 65536 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem extended_case2 :
    checkCaseLadder 18 6 31 103 23362 (case2Layers10000 ++ newLayers2)
      (case2Chunks10000 ++ newChunks2) = true := by
  decide +kernel

theorem counterexample_gt_10_pow_23362 {n : ℕ} (h : IsCarmichaelCounterexample n) :
    10 ^ 23362 < n := by
  obtain ⟨c₁, h₁⟩ := exists_case1Certificate_of_ladder (by decide : 2 ^ 5 ≤ 4 * 9) extended_case1
  obtain ⟨c₂, h₂⟩ := exists_case2Certificate_of_ladder (by decide : 2 ^ 6 ≤ 4 * 27) extended_case2
  let c : CarmichaelBoundCertificate := ⟨c₁, c₂⟩
  have hc : 23362 ≤ c.digits := le_min ((by decide : 23362 ≤ 25204).trans h₁) h₂
  have hpos : 0 < c.digits := (by decide : 0 < 23362).trans_le hc
  exact (Nat.pow_le_pow_right (by decide : 0 < 10) hc).trans_lt
    (carmichael_bound_strict_from_certificate c hpos h)

theorem partner_through_10_pow_23362 {n : ℕ} (hn : 1 ≤ n) (hsize : n ≤ 10 ^ 23362) :
    ∃ m : ℕ, m ≠ n ∧ 1 ≤ m ∧ Nat.totient m = Nat.totient n := by
  classical
  by_contra h
  have hcounter : IsCarmichaelCounterexample n := by
    refine ⟨hn, fun m hm => ?_⟩
    have hm0 := Nat.totient_pos.mp (hm.symm ▸ Nat.totient_pos.mpr hn)
    exact by_contradiction fun hne => h ⟨m, hne, hm0, hm⟩
  exact (counterexample_gt_10_pow_23362 hcounter).not_ge hsize

set_option pp.fullNames true in
#print axioms counterexample_gt_10_pow_23362

set_option pp.fullNames true in
#print axioms partner_through_10_pow_23362

end CarmichaelTotient.Batch45



namespace SharpBounds
/-- Verified Carmichael totient prefix `[1, C]`: every `1 ≤ n ≤ C` shares `φ(n)` with some `m ≠ n`. -/
def target_pred (C : ℝ) : Prop :=
  1 ≤ C ∧ ∀ n : ℕ, 1 ≤ n → (n : ℝ) ≤ C → ∃ m : ℕ, m ≠ n ∧ Nat.totient m = Nat.totient n


set_option exponentiation.threshold 65536 in
theorem target_bound : target_pred (100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) := by
  refine ⟨by norm_num, ?_⟩
  intro n hn hcap
  have hcapEq : (10 : ℝ) ^ 308 = (100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) := by norm_num
  rw [← hcapEq] at hcap
  have hncap : n ≤ (10 : ℕ) ^ 308 := by exact_mod_cast hcap
  have hnwide : n ≤ (10 : ℕ) ^ 23362 :=
    hncap.trans (Nat.pow_le_pow_right (by decide : 0 < 10) (by decide : 308 ≤ 23362))
  obtain ⟨m, hne, _, htot⟩ := CarmichaelTotient.Batch45.partner_through_10_pow_23362 hn hnwide
  exact ⟨m, hne, htot⟩

set_option pp.fullNames true in
#print axioms target_bound

end SharpBounds
