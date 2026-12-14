import MertensFunctionDag.Specs
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.Algebra.BigOperators.Ring.Finset

open scoped Classical

namespace MertensFunctionDag.SubRootMertensPrefixShard100

private def muFast : ℕ → ℕ → ℤ
  | 0, n => if n = 1 then 1 else 0
  | fuel + 1, n =>
    if n = 1 then 1 else
      let p := n.minFac
      let q := n / p
      if p ∣ q then 0 else -muFast fuel q

private theorem muFast_eq (fuel n : ℕ) (hn : 0 < n) (hb : n ≤ 2^fuel) :
    muFast fuel n = ArithmeticFunction.moebius n := by
  induction fuel generalizing n with
  | zero =>
    have h : n = 1 := by simp at hb; omega
    subst n
    simp [muFast]
  | succ fuel ih =>
    by_cases h : n = 1
    · subst n
      simp [muFast]
    · let p := n.minFac
      let q := n / p
      have hp : p.Prime := Nat.minFac_prime h
      have hpd : p ∣ n := Nat.minFac_dvd n
      have hmul : p * q = n := Nat.mul_div_cancel' hpd
      have hq : 0 < q := Nat.div_pos (Nat.le_of_dvd hn hpd) hp.pos
      have hqle : q ≤ 2^fuel := by
        apply Nat.le_of_mul_le_mul_left _ hp.pos
        rw [hmul]
        exact hb.trans (by rw [pow_succ, Nat.mul_comm]; exact Nat.mul_le_mul_right _ hp.two_le)
      rw [muFast, ite_eq_right h]
      change (if p ∣ q then 0 else -muFast fuel q) = ArithmeticFunction.moebius n
      by_cases hpq : p ∣ q
      · apply Eq.trans (ite_eq_left hpq)
        symm
        apply ArithmeticFunction.moebius_eq_zero_of_not_squarefree
        intro hsq
        exact Nat.squarefree_iff_prime_squarefree.mp hsq p hp
          (hmul ▸ Nat.mul_dvd_mul_left p hpq)
      · rw [ite_eq_right hpq, ih q hq hqle]
        calc
          _ = ArithmeticFunction.moebius p * ArithmeticFunction.moebius q := by
            rw [ArithmeticFunction.moebius_apply_prime hp, neg_one_mul]
          _ = ArithmeticFunction.moebius (p*q) :=
            (ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime (hp.coprime_iff_not_dvd.mpr hpq)).symm
          _ = _ := by rw [hmul]

private def prefixM : ℕ → ℤ
  | 0 => 0
  | n + 1 => prefixM n + muFast 10 (n+1)

private theorem prefix_eq (n : ℕ) (hn : n ≤ 1024) :
    prefixM n = ∑ k ∈ Finset.Icc 1 n, ArithmeticFunction.moebius k := by
  induction n with
  | zero => simp [prefixM]
  | succ n ih =>
    rw [prefixM, ih (by omega), muFast_eq 10 (n+1) (by omega) (by simpa using hn),
      Finset.sum_Icc_succ_top (show 1 ≤ n + 1 by omega)]

private def scanBounds (check : ℕ → ℤ → Bool) (n : ℕ) (v : ℤ) : ℕ → Bool
  | 0 => true
  | k + 1 => check n v && scanBounds check (n+1) (v + muFast 10 (n+1)) k

private theorem scanBounds_sound (check : ℕ → ℤ → Bool) (start k n : ℕ)
    (hn : start ≤ n) (he : n < start + k)
    (h : scanBounds check start (prefixM start) k = true) : check n (prefixM n) = true := by
  induction k generalizing start with
  | zero => omega
  | succ k ih =>
    have h' : check start (prefixM start) = true ∧
        scanBounds check (start+1) (prefixM (start+1)) k = true := by
      simpa only [scanBounds, Bool.and_eq_true, prefixM] using h
    by_cases hs : n = start
    · simpa only [hs] using h'.1
    · exact ih (start+1) (by omega) (by omega) h'.2

private def squareBound (n : ℕ) (v : ℤ) : Bool := decide (v^2 ≤ (n : ℤ))

set_option maxRecDepth 4096 in
private theorem prefix_certificate : scanBounds squareBound 1 (prefixM 1) 100 = true := by
  decide +kernel

private theorem cast_prefix_eq {n : ℕ} (hn : n ≤ 1024) :
    Specs.mertensSum n = (prefixM n : ℝ) := by
  rw [prefix_eq n hn, Int.cast_sum, Specs.mertensSum, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro k _
  by_cases hk : Squarefree k
  · have hDistinct := (ArithmeticFunction.cardDistinctFactors_eq_cardFactors_iff_squarefree
      hk.ne_zero).mpr hk
    rw [ArithmeticFunction.cardDistinctFactors_eq_card_primeFactors] at hDistinct
    rw [ite_eq_left hk, ArithmeticFunction.moebius_apply_of_squarefree hk, ← hDistinct,
        Int.cast_pow, Int.cast_neg, Int.cast_one]
  · rw [ite_eq_right hk, ArithmeticFunction.moebius_eq_zero_of_not_squarefree hk, Int.cast_zero]

theorem sub_root_mertens_100_ok : MertensFunctionDag.Specs.SubRootMertensPrefixShard100Spec := by

  intro N hN hN100
  have hc : (prefixM N)^2 ≤ (N : ℤ) :=
    of_decide_eq_true (scanBounds_sound squareBound 1 100 N hN (by omega) prefix_certificate)
  have hcR : (prefixM N : ℝ)^2 ≤ (N : ℝ) := by exact_mod_cast hc
  rw [cast_prefix_eq (by omega : N ≤ 1024)]
  apply (sq_le_sq₀ (abs_nonneg _) (Real.sqrt_nonneg _)).mp
  simpa only [sq_abs, Real.sq_sqrt (Nat.cast_nonneg _)] using hcR


end MertensFunctionDag.SubRootMertensPrefixShard100
