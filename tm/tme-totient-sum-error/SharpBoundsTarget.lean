import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.NormNum
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.NumberTheory.LSeries.HurwitzZetaValues
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

open scoped BigOperators ArithmeticFunction.Moebius
open Filter Real

namespace CrowdSharpTotient

noncomputable def moebiusWeight (n : ℕ) : ℝ := (μ n : ℝ) / (n : ℝ) ^ 2

private theorem norm_moebiusWeight (n : ℕ) : ‖moebiusWeight n‖ ≤ 1 / (n : ℝ) ^ 2 := by
  rw [moebiusWeight, Real.norm_eq_abs, abs_div, abs_of_nonneg (sq_nonneg (n : ℝ))]
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := n))

private theorem summable_moebius_weight : Summable moebiusWeight :=
  (summable_one_div_nat_pow.mpr (by decide : 1 < 2)).of_norm_bounded norm_moebiusWeight

/-- The main coefficient in the Möbius expansion of the summatory totient. -/
theorem moebius_square_hasSum : HasSum moebiusWeight (6 / Real.pi ^ 2) := by
  have h2 : 1 < (2 : ℂ).re := by norm_num
  have hEuler := LSeries_one_mul_Lseries_moebius h2
  rw [LSeries_one_eq_riemannZeta h2, riemannZeta_two] at hEuler
  have hcast : (↑(∑' n, moebiusWeight n) : ℂ) =
      LSeries (fun n => (μ n : ℂ)) 2 := by
    rw [Complex.ofReal_tsum, LSeries]
    apply tsum_congr
    intro n
    by_cases hn : n = 0
    · subst n
      simp [moebiusWeight]
    · rw [LSeries.term_of_ne_zero hn, ← show ((2 : ℕ) : ℂ) = 2 from by norm_num,
        Complex.cpow_natCast]
      push_cast [moebiusWeight]
      rfl
  have hEuler' : ((Real.pi : ℂ) ^ 2 / 6) * (↑(∑' n, moebiusWeight n) : ℂ) = 1 := by
    rw [hcast]
    simpa only [ArithmeticFunction.intCoe_apply] using hEuler
  have hreal : (Real.pi ^ 2 / 6) * (∑' n, moebiusWeight n) = 1 := by
    exact_mod_cast hEuler'
  have hmain : (∑' n, moebiusWeight n) = 6 / Real.pi ^ 2 := by
    apply (eq_div_iff (pow_ne_zero _ Real.pi_pos.ne')).2
    linarith only [hreal]
  exact hmain ▸ summable_moebius_weight.hasSum

private theorem reciprocal_square_tail_bound (N : ℕ) (hN : 0 < N) :
    ∑' k : ℕ, (1 : ℝ) / ((N + k + 1 : ℕ) : ℝ) ^ 2 ≤ 1 / (N : ℝ) := by
  have hs : Summable (fun k : ℕ => (1 : ℝ) / ((N + k + 1 : ℕ) : ℝ) ^ 2) := by
    simpa only [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using
      (summable_nat_add_iff (N + 1)).2 (summable_one_div_nat_pow.mpr (by decide : 1 < 2))
  apply le_of_tendsto hs.hasSum.tendsto_sum_nat
  refine Eventually.of_forall fun M => ?_
  have hM : ∑ k ∈ Finset.range M,
      (1 : ℝ) / ((N + k + 1 : ℕ) : ℝ) ^ 2 ≤ 1 / (N : ℝ) - 1 / ((N + M : ℕ) : ℝ) := by
    induction M with
    | zero => simp
    | succ M ih =>
        rw [Finset.sum_range_succ]
        have hp : (0 : ℝ) < ((N + M : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < N + M)
        have hp' : (0 : ℝ) < ((N + M : ℕ) : ℝ) + 1 := by linarith
        have hstep : (1 : ℝ) / (((N + M : ℕ) : ℝ) + 1) ^ 2 ≤
            1 / ((N + M : ℕ) : ℝ) - 1 / (((N + M : ℕ) : ℝ) + 1) := by
          field_simp
          linarith
        push_cast [Nat.succ_eq_add_one] at *
        rw [← add_assoc]
        linarith only [ih, hstep]
  exact hM.trans (sub_le_self _ (by positivity))

/-- The omitted Möbius reciprocal squares are bounded by the unsigned telescoping tail. -/
theorem moebius_square_prefix_error (N : ℕ) (hN : 0 < N) :
    |(∑ n ∈ Finset.Icc 1 N, moebiusWeight n) - 6 / Real.pi ^ 2| ≤ 1 / (N : ℝ) := by
  have hsmall (k : ℕ) :
      ‖moebiusWeight (N + k + 1)‖ ≤ 1 / ((N + k + 1 : ℕ) : ℝ) ^ 2 :=
    norm_moebiusWeight _
  have hu : Summable (fun k : ℕ => (1 : ℝ) / ((N + k + 1 : ℕ) : ℝ) ^ 2) := by
    simpa only [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using
      (summable_nat_add_iff (N + 1)).2 (summable_one_div_nat_pow.mpr (by decide : 1 < 2))
  have htail := tsum_of_norm_bounded hu.hasSum hsmall
  have heq := summable_moebius_weight.sum_add_tsum_nat_add (N + 1)
  rw [moebius_square_hasSum.tsum_eq] at heq
  have hsum : ∑ n ∈ Finset.range (N + 1), moebiusWeight n =
      ∑ n ∈ Finset.Icc 1 N, moebiusWeight n := by
    symm
    apply Finset.sum_subset
    · intro n hn
      have := Finset.mem_Icc.mp hn
      exact Finset.mem_range.mpr (by omega)
    · intro n hn hnot
      have hh := Finset.mem_range.mp hn
      have h0 : n = 0 := by
        simp only [Finset.mem_Icc, not_and_or] at hnot
        omega
      simp [h0, moebiusWeight]
  rw [hsum] at heq
  rw [← heq, sub_add_cancel_left, abs_neg]
  rw [← Real.norm_eq_abs]
  apply le_trans _ (reciprocal_square_tail_bound N hN)
  simpa only [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using htail

/-- Inclusion-exclusion for multiples of four and nine bounds the squarefree harmonic weight. -/
theorem squarefree_harmonic_le (N : ℕ) :
    ∑ d ∈ Finset.Icc 1 N, |(μ d : ℝ)| / (d : ℝ) ≤
      (harmonic N : ℝ) - (harmonic (N / 4) : ℝ) / 4 - (harmonic (N / 9) : ℝ) / 9 + (harmonic (N / 36) : ℝ) / 36 := by
  have harmonic_real (n : ℕ) :
      (harmonic n : ℝ) = ∑ d ∈ Finset.Icc 1 n, (1 : ℝ) / (d : ℝ) := by
    rw [harmonic_eq_sum_Icc]
    push_cast
    simp only [one_div]
  have hFour : (∑ d ∈ (Finset.Icc 1 N).filter (fun d => 4 ∣ d), (1 : ℝ) / (d : ℝ)) =
      (harmonic (N / 4) : ℝ) / 4 := by
    rw [harmonic_real, div_eq_mul_inv, Finset.sum_mul]
    symm
    apply Finset.sum_bij (fun d _ => 4 * d)
    · intro d hd
      obtain ⟨hd₁, hd₂⟩ := Finset.mem_Icc.mp hd
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, dvd_mul_right 4 d⟩
    · intro a _ b _ h
      omega
    · intro b hb
      obtain ⟨hb, d, rfl⟩ := Finset.mem_filter.mp hb
      obtain ⟨hb₁, hb₂⟩ := Finset.mem_Icc.mp hb
      exact ⟨d, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, rfl⟩
    · intro d hd
      have hp : 0 < (d : ℝ) := by exact_mod_cast ((Finset.mem_Icc.mp hd).1)
      push_cast
      field_simp
  have hNine : (∑ d ∈ (Finset.Icc 1 N).filter (fun d => 9 ∣ d), (1 : ℝ) / (d : ℝ)) =
      (harmonic (N / 9) : ℝ) / 9 := by
    rw [harmonic_real, div_eq_mul_inv, Finset.sum_mul]
    symm
    apply Finset.sum_bij (fun d _ => 9 * d)
    · intro d hd
      obtain ⟨hd₁, hd₂⟩ := Finset.mem_Icc.mp hd
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, dvd_mul_right 9 d⟩
    · intro a _ b _ h
      omega
    · intro b hb
      obtain ⟨hb, d, rfl⟩ := Finset.mem_filter.mp hb
      obtain ⟨hb₁, hb₂⟩ := Finset.mem_Icc.mp hb
      exact ⟨d, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, rfl⟩
    · intro d hd
      have hp : 0 < (d : ℝ) := by exact_mod_cast ((Finset.mem_Icc.mp hd).1)
      push_cast
      field_simp
  have hBoth : (∑ d ∈ (Finset.Icc 1 N).filter (fun d => 36 ∣ d), (1 : ℝ) / (d : ℝ)) =
      (harmonic (N / 36) : ℝ) / 36 := by
    rw [harmonic_real, div_eq_mul_inv, Finset.sum_mul]
    symm
    apply Finset.sum_bij (fun d _ => 36 * d)
    · intro d hd
      obtain ⟨hd₁, hd₂⟩ := Finset.mem_Icc.mp hd
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, dvd_mul_right 36 d⟩
    · intro a _ b _ h
      omega
    · intro b hb
      obtain ⟨hb, d, rfl⟩ := Finset.mem_filter.mp hb
      obtain ⟨hb₁, hb₂⟩ := Finset.mem_Icc.mp hb
      exact ⟨d, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, rfl⟩
    · intro d hd
      have hp : 0 < (d : ℝ) := by exact_mod_cast ((Finset.mem_Icc.mp hd).1)
      push_cast
      field_simp
  rw [harmonic_real N, ← hFour, ← hNine, ← hBoth]
  simp only [Finset.sum_filter, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro d _
  have hmu (p : ℕ) (hp : p.Prime) (hd : p^2 ∣ d) : μ d = 0 :=
    ArithmeticFunction.moebius_eq_zero_of_not_squarefree
      (fun hsq => (Nat.squarefree_iff_prime_squarefree.mp hsq p hp) (by simpa [pow_two] using hd))
  by_cases h4 : 4 ∣ d
  · have hm := hmu 2 Nat.prime_two (by norm_num; exact h4)
    by_cases h9 : 9 ∣ d
    · have h36 : 36 ∣ d := (show Nat.lcm 4 9 ∣ d from Nat.lcm_dvd h4 h9)
      simp [h4, h9, h36, hm]
    · have h36 : ¬ 36 ∣ d := fun hd => h9 ((by decide : 9 ∣ 36).trans hd)
      simp [h4, h9, h36, hm]
  · have h36 : ¬ 36 ∣ d := fun hd => h4 ((by decide : 4 ∣ 36).trans hd)
    by_cases h9 : 9 ∣ d
    · have hm := hmu 3 Nat.prime_three (by norm_num; exact h9)
      simp [h4, h9, h36, hm]
    · have hm : |(μ d : ℝ)| ≤ 1 := by exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := d))
      simpa [h4, h9, h36] using div_le_div_of_nonneg_right hm (Nat.cast_nonneg d : (0 : ℝ) ≤ d)

private theorem triangular_floor_error (y : ℝ) (hy : 0 ≤ y) :
    |(Nat.floor y : ℝ) * ((Nat.floor y : ℝ) + 1) - y ^ 2| ≤ y := by
  let q : ℝ := Nat.floor y
  have hq : 0 ≤ q := Nat.cast_nonneg _
  have hqy : q ≤ y := Nat.floor_le hy
  have hyq : y ≤ q + 1 := (Nat.lt_floor_add_one y).le
  apply abs_le.mpr
  constructor
  · nlinarith only [mul_nonneg hy (sub_nonneg.mpr (show y - 1 ≤ q by linarith)),
      mul_le_mul_of_nonneg_left hyq hq]
  · nlinarith only [pow_le_pow_left₀ hq hqy 2, hqy]

/-- Finite Möbius inversion with the divisor sum arranged in rows. -/
theorem twice_summatory_totient (N : ℕ) :
    2 * (∑ n ∈ Finset.Icc 1 N, (Nat.totient n : ℝ)) =
      ∑ d ∈ Finset.Icc 1 N, (μ d : ℝ) * (↑(N / d : ℕ) : ℝ) * ((↑(N / d : ℕ) : ℝ) + 1) := by
  have hgauss (n : ℕ) (_ : 0 < n) :
      (∑ d ∈ n.divisors, (Nat.totient d : ℝ)) = n := by
    exact_mod_cast Nat.sum_totient n
  have hphi := ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq.mp hgauss
  have hswap :
      (∑ n ∈ Finset.Icc 1 N, ∑ p ∈ n.divisorsAntidiagonal, (μ p.1 : ℝ) * (p.2 : ℝ)) =
      ∑ d ∈ Finset.Icc 1 N, ∑ k ∈ Finset.Icc 1 (N / d), (μ d : ℝ) * (k : ℝ) := by
    rw [Finset.sum_sigma', Finset.sum_sigma']
    apply Finset.sum_bij (fun a _ => ⟨a.2.1, a.2.2⟩)
    · rintro ⟨n, d, k⟩ ha
      obtain ⟨hn, hdk⟩ := Finset.mem_sigma.mp ha
      obtain ⟨hdk', _⟩ := Nat.mem_divisorsAntidiagonal.mp hdk
      have hd : 0 < d := Nat.pos_of_ne_zero (Nat.left_ne_zero_of_mem_divisorsAntidiagonal hdk)
      have hk : 0 < k := Nat.pos_of_ne_zero (Nat.right_ne_zero_of_mem_divisorsAntidiagonal hdk)
      have hnN := (Finset.mem_Icc.mp hn).2
      have hdN : d ≤ N := (Nat.le_mul_of_pos_right _ hk).trans (by simpa [hdk'] using hnN)
      exact Finset.mem_sigma.mpr
        ⟨Finset.mem_Icc.mpr ⟨hd, hdN⟩,
          Finset.mem_Icc.mpr ⟨hk, (Nat.le_div_iff_mul_le hd).mpr
            (by simpa only [Nat.mul_comm k d, hdk'] using hnN)⟩⟩
    · rintro ⟨n, d, k⟩ ha ⟨m, e, j⟩ hb h
      simp only [Sigma.mk.inj_iff] at h
      obtain ⟨rfl, heq⟩ := h
      have hkj : k = j := eq_of_heq heq
      subst j
      have ha' := (Nat.mem_divisorsAntidiagonal.mp (Finset.mem_sigma.mp ha).2).1
      have hb' := (Nat.mem_divisorsAntidiagonal.mp (Finset.mem_sigma.mp hb).2).1
      change d * k = n at ha'
      change d * k = m at hb'
      subst n
      subst m
      rfl
    · rintro ⟨d, k⟩ hb
      obtain ⟨hd, hk⟩ := Finset.mem_sigma.mp hb
      have hd' : 0 < d := (Finset.mem_Icc.mp hd).1
      have hk' : 0 < k := (Finset.mem_Icc.mp hk).1
      have hprod := (Nat.le_div_iff_mul_le hd').mp ((Finset.mem_Icc.mp hk).2)
      have hpos : 0 < d * k := Nat.mul_pos hd' hk'
      exact ⟨⟨d * k, d, k⟩, Finset.mem_sigma.mpr
        ⟨Finset.mem_Icc.mpr ⟨hpos, by rwa [Nat.mul_comm]⟩,
          Nat.mem_divisorsAntidiagonal.mpr ⟨rfl, hpos.ne'⟩⟩, rfl⟩
    · intros
      rfl
  have hsum :
      ∑ n ∈ Finset.Icc 1 N, (Nat.totient n : ℝ) =
        ∑ d ∈ Finset.Icc 1 N, ∑ k ∈ Finset.Icc 1 (N / d), (μ d : ℝ) * (k : ℝ) := by
    rw [← hswap]
    exact Finset.sum_congr rfl fun n hn => (hphi n (Finset.mem_Icc.mp hn).1).symm
  have htriangle (m : ℕ) :
      2 * (∑ k ∈ Finset.Icc 1 m, (k : ℝ)) = (m : ℝ) * ((m : ℝ) + 1) := by
    have heq : ∑ k ∈ Finset.Icc 1 m, k = ∑ k ∈ Finset.range (m + 1), k := by
      apply Finset.sum_subset
      · intro k hk
        exact Finset.mem_range.mpr (by have := (Finset.mem_Icc.mp hk).2; omega)
      · intro k hk hn
        have := Finset.mem_range.mp hk
        simp only [Finset.mem_Icc, not_and_or] at hn
        omega
    have hnat := Finset.sum_range_id_mul_two (m + 1)
    rw [← heq, Nat.add_sub_cancel] at hnat
    have hreal : (∑ k ∈ Finset.Icc 1 m, (k : ℝ)) * 2 = ((m : ℝ) + 1) * m := by
      have hcast := congrArg (fun z : ℕ => (z : ℝ)) hnat
      simpa only [Nat.cast_mul, Nat.cast_sum, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat] using hcast
    linarith only [hreal]
  rw [hsum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro d _
  rw [← Finset.mul_sum, mul_left_comm, htriangle]
  ring

/-- The analytic tail of the coefficient-one-half totient estimate. -/
theorem half_totient_error_from_moebius (x : ℝ) (hx : 32768 ≤ x)
    (hIdentity : 2 * (∑ n ∈ Finset.Icc 1 (Nat.floor x), (Nat.totient n : ℝ)) =
      ∑ d ∈ Finset.Icc 1 (Nat.floor x),
        (μ d : ℝ) * (Nat.floor (x / (d : ℝ)) : ℝ) * ((Nat.floor (x / (d : ℝ)) : ℝ) + 1)) :
    |(∑ n ∈ Finset.Icc 1 (Nat.floor x), (Nat.totient n : ℝ)) -
        (3 / Real.pi ^ 2) * x ^ 2| ≤ (91 / 200 : ℝ) * x * Real.log x := by
  let N := Nat.floor x
  let I := Finset.Icc 1 N
  let S : ℝ := ∑ n ∈ I, (Nat.totient n : ℝ)
  let q (d : ℕ) : ℝ := Nat.floor (x / (d : ℝ))
  let W : ℝ := ∑ d ∈ I, |(μ d : ℝ)| / (d : ℝ)
  have hx0 : 0 < x := by linarith
  have hN : 32768 ≤ N := by exact (Nat.le_floor_iff hx0.le).mpr (by norm_num; exact hx)
  have hNp : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hW : W ≤ (2/3 : ℝ) * Real.log x + 37/36 + (4/9) * Real.log 2 + Real.log 3 / 6 := by
    have hs := squarefree_harmonic_le N
    have hu := harmonic_floor_le_one_add_log x (by linarith : (1 : ℝ) ≤ x)
    have hl4 := log_le_harmonic_floor (x / 4) (by positivity)
    have hl9 := log_le_harmonic_floor (x / 9) (by positivity)
    have hu36 := harmonic_floor_le_one_add_log (x / 36)
      (by linarith : (1 : ℝ) ≤ x / 36)
    rw [Nat.floor_div_ofNat, Real.log_div hx0.ne' (by norm_num)] at hl4 hl9 hu36
    have hlog4 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]
      norm_num
    have hlog9 : Real.log 9 = 2 * Real.log 3 := by
      rw [show (9 : ℝ) = 3 ^ (2 : ℕ) by norm_num, Real.log_pow]
      norm_num
    have hlog36 : Real.log 36 = Real.log 4 + Real.log 9 := by
      rw [show (36 : ℝ) = 4 * 9 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
    change W ≤ _ at hs
    change (harmonic N : ℝ) ≤ 1 + Real.log x at hu
    change Real.log x - Real.log 4 ≤ (harmonic (N / 4) : ℝ) at hl4
    change Real.log x - Real.log 9 ≤ (harmonic (N / 9) : ℝ) at hl9
    change (harmonic (N / 36) : ℝ) ≤ 1 + (Real.log x - Real.log 36) at hu36
    linarith only [hs, hu, hl4, hl9, hu36, hlog4, hlog9, hlog36]
  have hratio : x / (N : ℝ) ≤ 1 + 1 / 32768 := by
    have hX : x ≤ (N : ℝ) + 1 := (Nat.lt_floor_add_one x).le
    have hN' : (32768 : ℝ) ≤ N := by exact_mod_cast hN
    apply (div_le_iff₀ hNp).2
    linarith only [hX, hN']
  have hlog : 15 * Real.log 2 ≤ Real.log x := by
    have hmon := Real.log_le_log (by norm_num : (0 : ℝ) < 32768) hx
    rw [show (32768 : ℝ) = 2 ^ (15 : ℕ) by norm_num, Real.log_pow] at hmon
    simpa using hmon
  have hW' : W + x / (N : ℝ) ≤ (91/100 : ℝ) * Real.log x := by
    linarith only [hW, hratio, hlog, Real.log_two_gt_d9, Real.log_two_lt_d9, Real.log_three_lt_d9]
  have heq : 2 * (S - (3 / Real.pi ^ 2) * x ^ 2) =
      (∑ d ∈ I, (μ d : ℝ) * (q d * (q d + 1) - (x / (d : ℝ)) ^ 2)) +
        x ^ 2 * ((∑ d ∈ I, moebiusWeight d) - 6 / Real.pi ^ 2) := by
    have hid : 2 * S = ∑ d ∈ I, (μ d : ℝ) * q d * (q d + 1) := hIdentity
    have hscale : x ^ 2 * (∑ d ∈ I, moebiusWeight d) =
        ∑ d ∈ I, (μ d : ℝ) * (x / (d : ℝ)) ^ 2 := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro d hd
      rw [moebiusWeight, div_pow]
      ring
    simp_rw [mul_sub, ← mul_assoc, Finset.sum_sub_distrib]
    rw [hid, hscale]
    ring
  have htr :
      |∑ d ∈ I, (μ d : ℝ) * (q d * (q d + 1) - (x / (d : ℝ)) ^ 2)| ≤ x * W := by
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    dsimp only [W]
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro d _
    rw [abs_mul]
    calc
      _ ≤ |(μ d : ℝ)| * (x / (d : ℝ)) :=
        mul_le_mul_of_nonneg_left (triangular_floor_error _ (by positivity)) (abs_nonneg _)
      _ = _ := by ring
  have htail : |x ^ 2 * ((∑ d ∈ I, moebiusWeight d) - 6 / Real.pi ^ 2)| ≤
      x ^ 2 * (1 / (N : ℝ)) := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg x)]
    exact mul_le_mul_of_nonneg_left (moebius_square_prefix_error N (by omega)) (sq_nonneg x)
  have hh := (abs_add_le _ _).trans (add_le_add htr htail)
  rw [← heq, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at hh
  have hmul := mul_le_mul_of_nonneg_left hW' hx0.le
  change |S - _| ≤ _
  linarith only [hh, hmul, show x * (W + x / (N : ℝ)) = x * W + x ^ 2 * (1 / (N : ℝ)) by ring]

theorem half_totient_error_tail (x : ℝ) (hx : 32768 ≤ x) :
    |(∑ n ∈ Finset.Icc 1 (Nat.floor x), (Nat.totient n : ℝ)) -
        (3 / Real.pi ^ 2) * x ^ 2| ≤ (91 / 200 : ℝ) * x * Real.log x := by
  apply half_totient_error_from_moebius x hx
  simpa only [Nat.floor_div_natCast] using twice_summatory_totient (Nat.floor x)

#print axioms moebius_square_hasSum
#print axioms moebius_square_prefix_error
#print axioms squarefree_harmonic_le
#print axioms half_totient_error_from_moebius
#print axioms twice_summatory_totient
#print axioms half_totient_error_tail

end CrowdSharpTotient


namespace CrowdSharpTotient

private def totientFuel : ℕ → ℕ → ℕ
  | 0, _ => 0
  | fuel + 1, n =>
    if n ≤ 1 then n else
      let p := n.minFac
      let m := n / p
      totientFuel fuel m * (if m % p = 0 then p else p - 1)

private theorem totientFuel_correct (fuel n : ℕ) (h : n ≤ fuel) :
    totientFuel fuel n = n.totient := by
  induction fuel generalizing n with
  | zero =>
      have : n = 0 := by omega
      subst n
      simp [totientFuel]
  | succ fuel ih =>
      by_cases hn : n ≤ 1
      · rw [totientFuel, if_pos hn]
        obtain rfl | rfl : n = 0 ∨ n = 1 := by omega
        · simp
        · simp
      · rw [totientFuel, if_neg hn]
        let p := n.minFac
        let m := n / p
        have hp : p.Prime := Nat.minFac_prime (by omega)
        have hm : m < n := Nat.div_lt_self (by omega) hp.one_lt
        have hprod : m * p = n := Nat.div_mul_cancel (Nat.minFac_dvd n)
        change totientFuel fuel m * (if m % p = 0 then p else p - 1) = n.totient
        rw [ih m (by omega), ← hprod]
        by_cases hpm : p ∣ m
        · rw [ite_eq_left (Nat.dvd_iff_mod_eq_zero.mp hpm), Nat.mul_comm m p,
            Nat.totient_mul_of_dvd hpm, Nat.mul_comm p]
        · rw [ite_eq_right (fun hzero => hpm (Nat.dvd_iff_mod_eq_zero.mpr hzero)),
            Nat.mul_comm m p, Nat.totient_mul_of_prime_of_not_dvd hp hpm,
            Nat.mul_comm (p - 1)]

private def prefixTotient (n : ℕ) : ℕ := (Finset.Icc 1 n).sum Nat.totient

private theorem prefixTotient_step (n : ℕ) :
    prefixTotient (n + 1) = prefixTotient n + Nat.totient (n + 1) := by
  unfold prefixTotient
  exact Finset.sum_Icc_succ_top (by omega : 1 ≤ n + 1) Nat.totient

private def Row (n s : ℕ) : Prop :=
  2 * s * 1000000000 ≤ 2 * 303963550 * n ^ 2 + n * Nat.log2 n * 630763933 ∧
  2 * 303963552 * (n + 1) ^ 2 ≤ 2 * s * 1000000000 + n * Nat.log2 n * 630763933

private def rowCheck (n s : ℕ) : Bool :=
  Nat.ble (2 * s * 1000000000) (2 * 303963550 * n ^ 2 + n * Nat.log2 n * 630763933) &&
  Nat.ble (2 * 303963552 * (n + 1) ^ 2) (2 * s * 1000000000 + n * Nat.log2 n * 630763933)

private theorem rowCheck_correct (n s : ℕ) (h : rowCheck n s = true) : Row n s := by
  simpa only [rowCheck, Bool.and_eq_true, Nat.ble_eq, Row] using h

private def checkRows : List ℕ → ℕ → ℕ → Option ℕ
  | [], _, s => some s
  | t :: ts, n, s =>
    if (s + totientFuel (n + 1) (n + 1) == t) && rowCheck (n + 1) t then
      checkRows ts (n + 1) t
    else none

private structure CheckedPrefix (n s : ℕ) : Prop where
  sum_eq : prefixTotient n = s
  rows : ∀ m : ℕ, 4 ≤ m → m ≤ n → Row m (prefixTotient m)

private theorem prefix_base : CheckedPrefix 3 4 := ⟨by decide, by omega⟩

private theorem extend_prefix {n s t : ℕ} {rows : List ℕ} (h : CheckedPrefix n s)
    (hscan : checkRows rows n s = some t) : CheckedPrefix (n + rows.length) t := by
  induction rows generalizing n s t with
  | nil =>
      simp [checkRows] at hscan
      simpa [hscan] using h
  | cons u rows ih =>
      rw [checkRows] at hscan
      simp only [totientFuel_correct (n + 1) (n + 1) le_rfl] at hscan
      split at hscan
      next hs =>
        simp only [Bool.and_eq_true, beq_iff_eq] at hs
        obtain ⟨hs, hrow⟩ := hs
        have hstep : prefixTotient (n + 1) = u := by rw [prefixTotient_step, h.sum_eq, hs]
        have hnext : CheckedPrefix (n + 1) u := by
          refine ⟨hstep, fun m hm hm' => ?_⟩
          by_cases hmN : m ≤ n
          · exact h.rows m hm hmN
          · have hmn : m = n + 1 := by omega
            simpa only [hmn, hstep] using rowCheck_correct _ _ hrow
        have heq : n + (u :: rows).length = n + 1 + rows.length := by simp; omega
        rw [heq]
        exact ih hnext hscan
      next => contradiction

set_option maxRecDepth 8192 in
private theorem prefix_through_35 : CheckedPrefix 35 384 :=
  extend_prefix prefix_base (show checkRows [6, 10, 12, 18, 22, 28, 32, 42, 46, 58, 64, 72, 80, 96, 102, 120, 128, 140, 150, 172, 180, 200, 212, 230, 242, 270, 278, 308, 324, 344, 360, 384] 3 4 = some 384 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_67 : CheckedPrefix 67 1394 :=
  extend_prefix prefix_through_35 (show checkRows [396, 432, 450, 474, 490, 530, 542, 584, 604, 628, 650, 696, 712, 754, 774, 806, 830, 882, 900, 940, 964, 1000, 1028, 1086, 1102, 1162, 1192, 1228, 1260, 1308, 1328, 1394] 35 384 = some 1394 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_99 : CheckedPrefix 99 3004 :=
  extend_prefix prefix_through_67 (show checkRows [1426, 1470, 1494, 1564, 1588, 1660, 1696, 1736, 1772, 1832, 1856, 1934, 1966, 2020, 2060, 2142, 2166, 2230, 2272, 2328, 2368, 2456, 2480, 2552, 2596, 2656, 2702, 2774, 2806, 2902, 2944, 3004] 67 1394 = some 3004 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_131 : CheckedPrefix 131 5284 :=
  extend_prefix prefix_through_99 (show checkRows [3044, 3144, 3176, 3278, 3326, 3374, 3426, 3532, 3568, 3676, 3716, 3788, 3836, 3948, 3984, 4072, 4128, 4200, 4258, 4354, 4386, 4496, 4556, 4636, 4696, 4796, 4832, 4958, 5022, 5106, 5154, 5284] 99 3004 = some 5284 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_163 : CheckedPrefix 163 8154 :=
  extend_prefix prefix_through_131 (show checkRows [5324, 5432, 5498, 5570, 5634, 5770, 5814, 5952, 6000, 6092, 6162, 6282, 6330, 6442, 6514, 6598, 6670, 6818, 6858, 7008, 7080, 7176, 7236, 7356, 7404, 7560, 7638, 7742, 7806, 7938, 7992, 8154] 131 5284 = some 8154 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_195 : CheckedPrefix 195 11614 :=
  extend_prefix prefix_through_163 (show checkRows [8234, 8314, 8396, 8562, 8610, 8766, 8830, 8938, 9022, 9194, 9250, 9370, 9450, 9566, 9654, 9832, 9880, 10060, 10132, 10252, 10340, 10484, 10544, 10704, 10796, 10904, 10976, 11166, 11230, 11422, 11518, 11614] 163 8154 = some 11614 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_227 : CheckedPrefix 227 15766 :=
  extend_prefix prefix_through_195 (show checkRows [11698, 11894, 11954, 12152, 12232, 12364, 12464, 12632, 12696, 12856, 12958, 13090, 13186, 13366, 13414, 13624, 13728, 13868, 13974, 14142, 14214, 14394, 14502, 14646, 14726, 14918, 14990, 15212, 15308, 15428, 15540, 15766] 195 11614 = some 15766 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_259 : CheckedPrefix 259 20504 :=
  extend_prefix prefix_through_227 (show checkRows [15838, 16066, 16154, 16274, 16386, 16618, 16690, 16874, 16990, 17146, 17242, 17480, 17544, 17784, 17894, 18056, 18176, 18344, 18424, 18640, 18760, 18924, 19024, 19274, 19346, 19566, 19692, 19820, 19948, 20204, 20288, 20504] 227 15766 = some 20504 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_291 : CheckedPrefix 291 25830 :=
  extend_prefix prefix_through_259 (show checkRows [20600, 20768, 20898, 21160, 21240, 21448, 21556, 21732, 21864, 22132, 22204, 22474, 22602, 22746, 22882, 23082, 23170, 23446, 23584, 23764, 23860, 24140, 24232, 24514, 24654, 24798, 24918, 25158, 25254, 25526, 25638, 25830] 259 20504 = some 25830 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_323 : CheckedPrefix 323 31864 :=
  extend_prefix prefix_through_291 (show checkRows [25974, 26266, 26350, 26582, 26726, 26906, 27054, 27318, 27398, 27650, 27800, 28000, 28144, 28384, 28480, 28786, 28906, 29110, 29230, 29540, 29636, 29948, 30104, 30248, 30404, 30720, 30824, 31104, 31232, 31444, 31576, 31864] 291 25830 = some 31864 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_355 : CheckedPrefix 355 38454 :=
  extend_prefix prefix_through_323 (show checkRows [31972, 32212, 32374, 32590, 32750, 33026, 33106, 33436, 33600, 33816, 33982, 34246, 34342, 34678, 34834, 35058, 35186, 35486, 35594, 35888, 36056, 36232, 36404, 36750, 36862, 37210, 37330, 37546, 37706, 38058, 38174, 38454] 323 31864 = some 38454 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_387 : CheckedPrefix 387 45624 :=
  extend_prefix prefix_through_355 (show checkRows [38630, 38822, 39000, 39358, 39454, 39796, 39976, 40196, 40340, 40628, 40748, 41114, 41290, 41530, 41674, 41986, 42106, 42478, 42638, 42838, 43022, 43358, 43466, 43844, 43988, 44240, 44430, 44812, 44940, 45180, 45372, 45624] 355 38454 = some 45624 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_419 : CheckedPrefix 419 53560 :=
  extend_prefix prefix_through_387 (show checkRows [45816, 46204, 46300, 46652, 46820, 47080, 47276, 47588, 47708, 48104, 48302, 48518, 48678, 49078, 49210, 49570, 49770, 49986, 50154, 50514, 50642, 51050, 51210, 51482, 51686, 52034, 52166, 52494, 52686, 52962, 53142, 53560] 387 45624 = some 53560 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_451 : CheckedPrefix 451 62034 :=
  extend_prefix prefix_through_419 (show checkRows [53656, 54076, 54286, 54562, 54770, 55090, 55230, 55590, 55802, 56042, 56210, 56640, 56784, 57216, 57396, 57620, 57836, 58232, 58376, 58814, 58974, 59226, 59418, 59860, 60004, 60356, 60578, 60874, 61066, 61514, 61634, 62034] 419 53560 = some 62034 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_483 : CheckedPrefix 483 71056 :=
  extend_prefix prefix_through_451 (show checkRows [62258, 62558, 62784, 63072, 63216, 63672, 63900, 64188, 64364, 64824, 64944, 65406, 65630, 65870, 66102, 66568, 66712, 67108, 67292, 67604, 67836, 68256, 68412, 68772, 68964, 69276, 69514, 69992, 70120, 70552, 70792, 71056] 451 62034 = some 71056 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_515 : CheckedPrefix 515 80840 :=
  extend_prefix prefix_through_483 (show checkRows [71276, 71660, 71822, 72308, 72548, 72872, 73040, 73530, 73690, 74138, 74354, 74594, 74834, 75254, 75418, 75916, 76116, 76448, 76698, 77200, 77344, 77744, 77964, 78276, 78528, 79036, 79164, 79596, 79852, 80176, 80432, 80840] 483 71056 = some 80840 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_547 : CheckedPrefix 547 91190 :=
  extend_prefix prefix_through_515 (show checkRows [81008, 81468, 81684, 82028, 82220, 82740, 82908, 83430, 83690, 83930, 84192, 84672, 84832, 85338, 85546, 85894, 86110, 86590, 86766, 87190, 87454, 87810, 88078, 88498, 88642, 89182, 89452, 89812, 90068, 90500, 90644, 91190] 515 80840 = some 91190 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_579 : CheckedPrefix 579 102128 :=
  extend_prefix prefix_through_547 (show checkRows [91462, 91822, 92022, 92526, 92702, 93170, 93446, 93734, 94010, 94566, 94746, 95250, 95442, 95762, 96042, 96604, 96788, 97236, 97518, 97842, 98122, 98690, 98834, 99404, 99644, 100024, 100264, 100704, 100896, 101472, 101744, 102128] 547 91190 = some 102128 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_611 : CheckedPrefix 611 113710 :=
  extend_prefix prefix_through_579 (show checkRows [102352, 102844, 103036, 103556, 103844, 104132, 104424, 105010, 105178, 105718, 105950, 106342, 106630, 107222, 107402, 107786, 108082, 108478, 108742, 109340, 109500, 110100, 110352, 110748, 111048, 111488, 111688, 112294, 112582, 112918, 113158, 113710] 579 102128 = some 113710 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_643 : CheckedPrefix 643 126032 :=
  extend_prefix prefix_through_611 (show checkRows [113902, 114514, 114820, 115140, 115380, 115996, 116200, 116818, 117058, 117454, 117764, 118292, 118484, 118984, 119296, 119656, 119968, 120544, 120688, 121318, 121630, 122050, 122366, 122870, 123078, 123582, 123862, 124282, 124538, 125178, 125390, 126032] 611 113710 = some 126032 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_675 : CheckedPrefix 675 138686 :=
  extend_prefix prefix_through_643 (show checkRows [126296, 126632, 126920, 127566, 127782, 128362, 128602, 128962, 129286, 129938, 130154, 130674, 130994, 131426, 131702, 132360, 132520, 133180, 133510, 133894, 134222, 134654, 134870, 135486, 135818, 136262, 136526, 137126, 137318, 137990, 138326, 138686] 643 126032 = some 138686 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_707 : CheckedPrefix 707 152222 :=
  extend_prefix prefix_through_675 (show checkRows [138998, 139674, 139898, 140474, 140730, 141182, 141482, 142164, 142380, 142924, 143218, 143674, 144010, 144634, 144810, 145500, 145844, 146204, 146550, 147102, 147326, 147966, 148314, 148778, 149018, 149718, 149934, 150582, 150902, 151270, 151622, 152222] 675 138686 = some 152222 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_739 : CheckedPrefix 739 166392 :=
  extend_prefix prefix_through_707 (show checkRows [152454, 153162, 153442, 153910, 154262, 154922, 155114, 155594, 155950, 156426, 156784, 157502, 157694, 158306, 158648, 159128, 159488, 160048, 160268, 160994, 161282, 161768, 162056, 162728, 162968, 163700, 164066, 164402, 164754, 165414, 165654, 166392] 707 152222 = some 166392 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_771 : CheckedPrefix 771 180928 :=
  extend_prefix prefix_through_739 (show checkRows [166680, 167112, 167424, 168166, 168406, 168998, 169370, 169862, 170182, 170818, 171018, 171768, 172136, 172636, 172972, 173572, 173788, 174544, 174922, 175362, 175650, 176410, 176662, 177310, 177690, 178074, 178456, 179152, 179408, 180176, 180416, 180928] 739 166392 = some 180928 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_803 : CheckedPrefix 803 196398 :=
  extend_prefix prefix_through_771 (show checkRows [181312, 182084, 182336, 182936, 183320, 183752, 184140, 184860, 185052, 185752, 186104, 186608, 186944, 187568, 187828, 188614, 189006, 189530, 189842, 190514, 190754, 191474, 191870, 192286, 192682, 193478, 193694, 194430, 194750, 195278, 195678, 196398] 771 180928 = some 196398 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_835 : CheckedPrefix 835 212240 :=
  extend_prefix prefix_through_803 (show checkRows [196662, 197190, 197550, 198086, 198486, 199294, 199510, 200320, 200656, 201196, 201556, 202204, 202460, 203216, 203624, 204056, 204376, 205196, 205468, 206290, 206698, 207098, 207446, 208272, 208536, 209364, 209692, 210244, 210628, 211300, 211576, 212240] 803 196398 = some 212240 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_867 : CheckedPrefix 867 228814 :=
  extend_prefix prefix_through_835 (show checkRows [212600, 213140, 213558, 214396, 214588, 215400, 215820, 216380, 216800, 217424, 217700, 218360, 218776, 219340, 219660, 220452, 220732, 221584, 221944, 222376, 222800, 223656, 223896, 224754, 225090, 225570, 226000, 226862, 227150, 227838, 228270, 228814] 835 212240 = some 228814 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_899 : CheckedPrefix 899 246086 :=
  extend_prefix prefix_through_867 (show checkRows [229174, 229954, 230178, 230970, 231402, 231978, 232374, 232974, 233262, 234138, 234576, 235160, 235480, 236360, 236612, 237494, 237878, 238342, 238784, 239670, 239958, 240714, 241066, 241606, 242050, 242878, 243174, 243886, 244270, 244798, 245246, 246086] 867 228814 = some 246086 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_931 : CheckedPrefix 931 263842 :=
  extend_prefix prefix_through_899 (show checkRows [246326, 247158, 247558, 248062, 248510, 249230, 249530, 250436, 250888, 251488, 251776, 252686, 252974, 253794, 254250, 254730, 255186, 255966, 256254, 257172, 257524, 258136, 258596, 259436, 259676, 260396, 260858, 261470, 261918, 262846, 263086, 263842] 899 246086 = some 263842 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_963 : CheckedPrefix 963 282198 :=
  extend_prefix prefix_through_931 (show checkRows [264306, 264926, 265392, 266032, 266320, 267256, 267652, 268276, 268644, 269584, 269896, 270776, 271240, 271672, 272092, 273038, 273350, 274214, 274574, 275206, 275590, 276542, 276854, 277614, 278090, 278650, 279128, 279944, 280200, 281130, 281562, 282198] 931 263842 = some 282198 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_995 : CheckedPrefix 995 301322 :=
  extend_prefix prefix_through_963 (show checkRows [282678, 283446, 283710, 284676, 285116, 285692, 286076, 287046, 287370, 288198, 288684, 289164, 289644, 290620, 290944, 291824, 292160, 292808, 293298, 294280, 294600, 295384, 295832, 296384, 296816, 297740, 297980, 298970, 299450, 300110, 300530, 301322] 963 282198 = some 301322 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_1027 : CheckedPrefix 1027 321024 :=
  extend_prefix prefix_through_995 (show checkRows [301650, 302646, 303144, 303792, 304192, 304912, 305244, 306172, 306672, 307200, 307702, 308638, 308926, 309934, 310334, 311006, 311446, 312458, 312770, 313442, 313946, 314618, 315126, 316144, 316400, 317420, 317852, 318452, 318964, 319764, 320088, 321024] 995 301322 = some 321024 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_1059 : CheckedPrefix 1059 341230 :=
  extend_prefix prefix_through_1027 (show checkRows [321536, 322124, 322532, 323562, 323898, 324930, 325390, 325918, 326350, 327310, 327654, 328692, 329076, 329768, 330288, 331176, 331512, 332232, 332754, 333450, 333970, 335018, 335258, 336308, 336832, 337480, 337960, 338800, 339120, 340020, 340526, 341230] 1027 321024 = some 341230 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_1091 : CheckedPrefix 1091 362280 :=
  extend_prefix prefix_through_1059 (show checkRows [341646, 342706, 343054, 344116, 344548, 345108, 345588, 346548, 346900, 347968, 348392, 348968, 349496, 350504, 350860, 351700, 352236, 352952, 353372, 354356, 354644, 355656, 356196, 356880, 357420, 358140, 358500, 359586, 360098, 360758, 361190, 362280] 1059 341230 = some 362280 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_1123 : CheckedPrefix 1123 383926 :=
  extend_prefix prefix_through_1091 (show checkRows [362568, 363660, 364206, 364782, 365326, 366422, 366782, 367718, 368118, 368850, 369354, 370456, 370808, 371576, 372044, 372764, 373316, 374424, 374712, 375712, 376264, 376888, 377444, 378332, 378692, 379808, 380312, 381056, 381440, 382484, 382804, 383926] 1091 362280 = some 383926 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_1155 : CheckedPrefix 1155 405804 :=
  extend_prefix prefix_through_1123 (show checkRows [384486, 385086, 385648, 386572, 386940, 388068, 388516, 389188, 389752, 390772, 391096, 392000, 392560, 393316, 393884, 394940, 395228, 396200, 396770, 397526, 398006, 398918, 399298, 400378, 400858, 401622, 402062, 403212, 403596, 404748, 405324, 405804] 1123 383926 = some 405804 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_1187 : CheckedPrefix 1187 428824 :=
  extend_prefix prefix_through_1155 (show checkRows [406348, 407404, 407788, 408868, 409316, 410072, 410564, 411726, 412110, 413038, 413558, 414334, 414910, 415906, 416194, 417364, 417948, 418652, 419238, 420158, 420494, 421554, 422094, 422874, 423338, 424518, 424910, 425846, 426422, 427046, 427638, 428824] 1155 405804 = some 428824 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_1219 : CheckedPrefix 1219 452296 :=
  extend_prefix prefix_through_1187 (show checkRows [429184, 430304, 430688, 431480, 432072, 433264, 433660, 434612, 435140, 435788, 436386, 437466, 437786, 438986, 439586, 440386, 440890, 441850, 442246, 443366, 443966, 444686, 445126, 446158, 446558, 447770, 448376, 449024, 449600, 450816, 451152, 452296] 1187 428824 = some 452296 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_1251 : CheckedPrefix 1251 476134 :=
  extend_prefix prefix_through_1219 (show checkRows [452776, 453496, 454048, 455270, 455654, 456494, 457106, 457922, 458534, 459762, 460082, 461312, 461792, 462608, 463224, 464088, 464496, 465732, 466350, 467046, 467526, 468678, 469074, 470194, 470814, 471470, 471998, 473174, 473558, 474806, 475306, 476134] 1219 452296 = some 476134 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_1283 : CheckedPrefix 1283 500994 :=
  extend_prefix prefix_through_1251 (show checkRows [476758, 477826, 478186, 479186, 479810, 480646, 481222, 482480, 482768, 483920, 484550, 485390, 486014, 486894, 487314, 488394, 489026, 489854, 490358, 491558, 491974, 493162, 493666, 494306, 494866, 496142, 496562, 497840, 498352, 499072, 499712, 500994] 1251 476134 = some 500994 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_1315 : CheckedPrefix 1315 526108 :=
  extend_prefix prefix_through_1283 (show checkRows [501418, 502442, 503084, 503804, 504332, 505620, 505956, 507246, 507822, 508682, 509328, 510192, 510624, 511920, 512500, 513364, 513844, 515144, 515504, 516806, 517454, 518126, 518778, 520084, 520516, 521476, 521996, 522788, 523428, 524628, 525060, 526108] 1283 500994 = some 526108 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_1347 : CheckedPrefix 1347 551932 :=
  extend_prefix prefix_through_1315 (show checkRows [526660, 527536, 528194, 529512, 529832, 531152, 531812, 532568, 533228, 534268, 534652, 535978, 536634, 537518, 537950, 539160, 539592, 540852, 541468, 542172, 542836, 543976, 544420, 545644, 546172, 547060, 547660, 548908, 549292, 550364, 551036, 551932] 1315 526108 = some 551932 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_1379 : CheckedPrefix 1379 578564 :=
  extend_prefix prefix_through_1347 (show checkRows [552604, 553864, 554224, 555376, 556000, 556800, 557476, 558556, 559004, 560280, 560856, 561756, 562268, 563628, 564080, 565368, 565968, 566544, 567226, 568592, 569024, 570356, 570900, 571812, 572400, 573772, 574228, 575228, 575900, 576764, 577388, 578564] 1347 551932 = some 578564 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_1411 : CheckedPrefix 1411 605760 :=
  extend_prefix prefix_through_1379 (show checkRows [578916, 580296, 580986, 581906, 582594, 583698, 584058, 585354, 586046, 586970, 587522, 588794, 589242, 590430, 591070, 591790, 592486, 593746, 594210, 595608, 596088, 597020, 597720, 599040, 599472, 600592, 601240, 602032, 602672, 604080, 604448, 605760] 1379 578564 = some 605760 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_1443 : CheckedPrefix 1443 633368 :=
  extend_prefix prefix_through_1411 (show checkRows [606464, 607400, 608000, 609128, 609592, 610888, 611596, 612436, 612996, 614172, 614640, 616062, 616766, 617486, 618146, 619572, 619956, 621384, 621864, 622800, 623512, 624944, 625420, 626380, 627096, 628052, 628770, 630208, 630592, 631892, 632504, 633368] 1411 605760 = some 633368 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_1475 : CheckedPrefix 1475 661912 :=
  extend_prefix prefix_through_1443 (show checkRows [634052, 635140, 635620, 637066, 637786, 638578, 639138, 640588, 641028, 642480, 643206, 643974, 644550, 645930, 646416, 647874, 648450, 649422, 650094, 651174, 651654, 652822, 653554, 654526, 655258, 656602, 656938, 658408, 659112, 660092, 660752, 661912] 1443 633368 = some 661912 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_1507 : CheckedPrefix 1507 690936 :=
  extend_prefix prefix_through_1475 (show checkRows [662392, 663652, 664390, 665286, 665862, 667342, 667774, 669256, 669880, 670600, 671342, 672828, 673308, 674796, 675388, 676228, 676972, 678464, 678956, 680012, 680652, 681648, 682284, 683782, 684182, 685586, 686336, 687332, 688068, 689076, 689576, 690936] 1475 661912 = some 690936 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_1539 : CheckedPrefix 1539 720486 :=
  extend_prefix prefix_through_1507 (show checkRows [691608, 692612, 693212, 694722, 695154, 696562, 697318, 698118, 698874, 700314, 700754, 702014, 702590, 703526, 704286, 705808, 706312, 707512, 708160, 709176, 709936, 711316, 711700, 713230, 713994, 714858, 715554, 716778, 717290, 718746, 719514, 720486] 1507 690936 = some 720486 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_1571 : CheckedPrefix 1571 751018 :=
  extend_prefix prefix_through_1539 (show checkRows [720966, 722418, 722930, 724472, 725240, 726056, 726828, 727980, 728484, 730032, 730632, 731552, 732320, 733872, 734304, 735544, 736320, 737352, 738072, 739630, 740014, 741346, 742046, 743086, 743790, 745038, 745542, 747108, 747780, 748824, 749448, 751018] 1539 720486 = some 751018 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_1603 : CheckedPrefix 1603 781728 :=
  extend_prefix prefix_through_1571 (show checkRows [751538, 752858, 753644, 754364, 755148, 756624, 757148, 758726, 759350, 760310, 760982, 762564, 763044, 764308, 765028, 766040, 766832, 768188, 768604, 770116, 770908, 771952, 772748, 773868, 774300, 775896, 776632, 777592, 778232, 779832, 780360, 781728] 1571 751018 = some 781728 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_1635 : CheckedPrefix 1635 813012 :=
  extend_prefix prefix_through_1603 (show checkRows [782528, 783376, 784096, 785702, 786230, 787838, 788366, 789434, 790154, 791766, 792302, 793454, 794254, 795094, 795902, 797520, 797952, 799572, 800382, 801462, 802134, 803334, 803874, 805500, 806220, 807300, 807948, 809340, 809852, 811392, 812148, 813012] 1603 781728 = some 813012 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_1667 : CheckedPrefix 1667 845440 :=
  extend_prefix prefix_through_1635 (show checkRows [813828, 815464, 815896, 817376, 818016, 819108, 819928, 821488, 822032, 823136, 823958, 825038, 825854, 827390, 827790, 829302, 829998, 831006, 831832, 833152, 833680, 835336, 836164, 837100, 837756, 839256, 839808, 841470, 842238, 843102, 843774, 845440] 1635 813012 = some 845440 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_1699 : CheckedPrefix 1699 878452 :=
  extend_prefix prefix_through_1667 (show checkRows [845992, 847660, 848324, 849436, 850156, 851584, 852124, 853444, 854280, 855288, 856126, 857710, 858094, 859734, 860546, 861506, 862346, 863690, 864250, 865690, 866530, 867654, 868278, 869862, 870414, 872106, 872766, 873662, 874494, 876190, 876754, 878452] 1667 845440 = some 878452 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_1731 : CheckedPrefix 1731 911214 :=
  extend_prefix prefix_through_1699 (show checkRows [879092, 880064, 880856, 882416, 882976, 884176, 885028, 886164, 886884, 888592, 889024, 890648, 891496, 892636, 893492, 894668, 895148, 896748, 897606, 898746, 899418, 901138, 901618, 903340, 904200, 905080, 905942, 907502, 908078, 909374, 910062, 911214] 1699 878452 = some 911214 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_1763 : CheckedPrefix 1763 945810 :=
  extend_prefix prefix_through_1731 (show checkRows [912078, 913810, 914354, 915738, 916458, 917610, 918390, 920046, 920494, 922234, 923026, 924010, 924874, 926266, 926842, 928588, 929380, 930420, 931020, 932652, 933228, 934980, 935856, 936720, 937596, 939096, 939680, 941438, 942078, 943250, 944130, 945810] 1731 911214 = some 945810 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_1795 : CheckedPrefix 1795 980110 :=
  extend_prefix prefix_through_1763 (show checkRows [946314, 947722, 948604, 949684, 950452, 952132, 952596, 953916, 954800, 955976, 956862, 958262, 958838, 960614, 961370, 962554, 963258, 964890, 965430, 967212, 968100, 968868, 969696, 971482, 972074, 973862, 974574, 975762, 976530, 978150, 978678, 980110] 1763 945810 = some 980110 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_1827 : CheckedPrefix 1827 1015010 :=
  extend_prefix prefix_through_1795 (show checkRows [981006, 982202, 983042, 984578, 985058, 986858, 987690, 988890, 989690, 991058, 991562, 993218, 994114, 995302, 996022, 997832, 998432, 999944, 1000850, 1001730, 1002634, 1004350, 1004950, 1006646, 1007222, 1008434, 1009344, 1011166, 1011742, 1013182, 1014002, 1015010] 1795 980110 = some 1015010 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_1859 : CheckedPrefix 1859 1051162 :=
  extend_prefix prefix_through_1827 (show checkRows [1015922, 1017662, 1018142, 1019972, 1020884, 1021988, 1022768, 1024232, 1024808, 1026468, 1027386, 1028610, 1029314, 1030886, 1031498, 1033226, 1034146, 1035106, 1035946, 1037792, 1038272, 1040078, 1040798, 1042030, 1042954, 1044682, 1045294, 1046542, 1047438, 1048674, 1049602, 1051162] 1827 1015010 = some 1051162 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_1891 : CheckedPrefix 1891 1087812 :=
  extend_prefix prefix_through_1859 (show checkRows [1051642, 1053502, 1054258, 1055446, 1056374, 1057862, 1058482, 1060348, 1061280, 1062336, 1062976, 1064846, 1065422, 1067294, 1068230, 1069230, 1070022, 1071898, 1072522, 1074400, 1075136, 1076216, 1077156, 1078764, 1079388, 1080732, 1081612, 1082764, 1083692, 1085580, 1086012, 1087812] 1859 1051162 = some 1087812 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_1923 : CheckedPrefix 1923 1124838 :=
  extend_prefix prefix_through_1891 (show checkRows [1088652, 1089912, 1090858, 1092370, 1092994, 1094614, 1095478, 1096738, 1097458, 1099358, 1099990, 1101710, 1102478, 1103486, 1104438, 1106344, 1106968, 1108772, 1109532, 1110540, 1111492, 1113404, 1113964, 1115492, 1116448, 1117708, 1118524, 1120324, 1120836, 1122628, 1123558, 1124838] 1891 1087812 = some 1124838 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_1955 : CheckedPrefix 1955 1162482 :=
  extend_prefix prefix_through_1923 (show checkRows [1125702, 1126902, 1127538, 1129378, 1130338, 1131622, 1132390, 1134320, 1134848, 1136780, 1137746, 1138754, 1139634, 1141410, 1141986, 1143642, 1144410, 1145702, 1146672, 1148520, 1149168, 1150720, 1151548, 1152708, 1153680, 1155628, 1156108, 1158058, 1159018, 1160098, 1161074, 1162482] 1923 1124838 = some 1162482 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_1987 : CheckedPrefix 1987 1201058 :=
  extend_prefix prefix_through_1955 (show checkRows [1163130, 1164966, 1165846, 1167150, 1167822, 1169694, 1170342, 1172142, 1173122, 1174162, 1175144, 1176824, 1177464, 1179244, 1180028, 1181324, 1182220, 1184192, 1184744, 1186304, 1187168, 1188484, 1189408, 1191386, 1191866, 1193558, 1194548, 1195868, 1196828, 1198412, 1199072, 1201058] 1955 1162482 = some 1201058 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_2019 : CheckedPrefix 2019 1239808 :=
  extend_prefix prefix_through_1987 (show checkRows [1201898, 1203050, 1203842, 1205642, 1206298, 1208290, 1209286, 1210150, 1211146, 1213142, 1213790, 1215788, 1216588, 1217820, 1218540, 1220542, 1221206, 1222806, 1223734, 1225066, 1226066, 1227746, 1228274, 1230284, 1231288, 1232488, 1233424, 1234864, 1235440, 1237456, 1238464, 1239808] 1987 1201058 = some 1239808 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_2051 : CheckedPrefix 2051 1279502 :=
  extend_prefix prefix_through_2019 (show checkRows [1240608, 1242540, 1243212, 1244844, 1245724, 1246804, 1247816, 1249842, 1250466, 1252494, 1253166, 1254518, 1255526, 1257434, 1258106, 1259546, 1260562, 1261714, 1262732, 1264770, 1265282, 1267154, 1268174, 1269530, 1270394, 1272026, 1272626, 1274562, 1275586, 1276950, 1277750, 1279502] 2019 1239808 = some 1279502 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_2083 : CheckedPrefix 2083 1319890 :=
  extend_prefix prefix_through_2051 (show checkRows [1280150, 1282202, 1283138, 1284226, 1285250, 1287010, 1287598, 1289558, 1290374, 1291742, 1292772, 1294834, 1295506, 1296898, 1297930, 1299178, 1300098, 1302166, 1302694, 1304638, 1305502, 1306882, 1307842, 1309482, 1310170, 1312150, 1313188, 1314268, 1315036, 1317116, 1317808, 1319890] 2051 1279502 = some 1319890 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_2115 : CheckedPrefix 2115 1360274 :=
  extend_prefix prefix_through_2083 (show checkRows [1320930, 1322034, 1322922, 1325008, 1325680, 1327768, 1328488, 1329768, 1330812, 1332396, 1333092, 1334764, 1335804, 1337196, 1338244, 1340342, 1340822, 1342722, 1343772, 1345172, 1346220, 1347900, 1348548, 1350312, 1351272, 1352568, 1353408, 1355518, 1356158, 1358270, 1359170, 1360274] 2083 1319890 = some 1360274 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_2147 : CheckedPrefix 2147 1402156 :=
  extend_prefix prefix_through_2115 (show checkRows [1361286, 1363302, 1364006, 1365950, 1366782, 1367982, 1369042, 1370962, 1371658, 1373258, 1374320, 1375736, 1376600, 1378728, 1379288, 1381418, 1382378, 1383782, 1384742, 1386182, 1386886, 1389022, 1390090, 1391410, 1392258, 1394398, 1394974, 1397116, 1398172, 1399132, 1400140, 1402156] 2115 1360274 = some 1402156 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_2179 : CheckedPrefix 2179 1444292 :=
  extend_prefix prefix_through_2147 (show checkRows [1402868, 1404704, 1405544, 1406972, 1408044, 1410196, 1410912, 1412632, 1413472, 1414908, 1415892, 1417908, 1418484, 1420644, 1421656, 1422880, 1423960, 1425688, 1426372, 1428332, 1429412, 1430852, 1431572, 1433564, 1434284, 1436364, 1437450, 1438570, 1439594, 1441454, 1442114, 1444292] 2147 1402156 = some 1444292 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_2211 : CheckedPrefix 2211 1486556 :=
  extend_prefix prefix_through_2179 (show checkRows [1445156, 1446608, 1447698, 1449786, 1450362, 1451946, 1453038, 1454496, 1455588, 1457568, 1458144, 1460016, 1461104, 1462448, 1463544, 1465296, 1466016, 1468044, 1468980, 1470444, 1471244, 1473344, 1474076, 1476278, 1477286, 1478294, 1479396, 1481602, 1482306, 1484468, 1485236, 1486556] 2179 1444292 = some 1486556 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_2243 : CheckedPrefix 2243 1530488 :=
  extend_prefix prefix_through_2211 (show checkRows [1487492, 1489704, 1490424, 1492192, 1493296, 1494772, 1495880, 1497776, 1498352, 1500572, 1501572, 1502868, 1503972, 1505732, 1506356, 1508436, 1509548, 1511032, 1511920, 1514032, 1514752, 1516432, 1517548, 1518732, 1519740, 1521976, 1522720, 1524958, 1525726, 1527202, 1528246, 1530488] 2211 1486556 = some 1530488 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_2275 : CheckedPrefix 2275 1574010 :=
  extend_prefix prefix_through_2243 (show checkRows [1531128, 1532920, 1534042, 1535314, 1536434, 1538498, 1539098, 1541348, 1542472, 1543972, 1544896, 1546496, 1547232, 1549392, 1550520, 1552020, 1552916, 1554644, 1555316, 1557476, 1558604, 1559804, 1560824, 1563090, 1563738, 1566006, 1566910, 1568422, 1569542, 1571814, 1572570, 1574010] 2243 1530488 = some 1574010 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_2307 : CheckedPrefix 2307 1618346 :=
  extend_prefix prefix_through_2275 (show checkRows [1575146, 1576466, 1577522, 1579706, 1580282, 1582562, 1583534, 1585054, 1586194, 1588018, 1588774, 1591060, 1592020, 1593316, 1594228, 1596412, 1597172, 1599464, 1600544, 1601696, 1602656, 1604952, 1605716, 1607696, 1608576, 1609968, 1611118, 1613050, 1613818, 1615658, 1616810, 1618346] 2275 1574010 = some 1618346 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_2339 : CheckedPrefix 2339 1664036 :=
  extend_prefix prefix_through_2307 (show checkRows [1619498, 1621806, 1622286, 1624596, 1625684, 1627220, 1628276, 1630124, 1630892, 1632872, 1633952, 1635496, 1636392, 1638492, 1639248, 1641448, 1642432, 1643632, 1644794, 1646930, 1647698, 1649874, 1650802, 1652098, 1653138, 1655470, 1656246, 1658110, 1659262, 1660702, 1661698, 1664036] 2307 1618346 = some 1664036 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_2371 : CheckedPrefix 2371 1709900 :=
  extend_prefix prefix_through_2339 (show checkRows [1664612, 1666952, 1668122, 1669522, 1670690, 1672274, 1672978, 1675324, 1676496, 1678008, 1678928, 1681278, 1681950, 1684110, 1685170, 1686418, 1687498, 1689854, 1690634, 1692650, 1693578, 1695150, 1696330, 1698538, 1699322, 1701002, 1701938, 1703510, 1704662, 1706906, 1707530, 1709900] 2339 1664036 = some 1709900 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_2403 : CheckedPrefix 2403 1756176 :=
  extend_prefix prefix_through_2371 (show checkRows [1711084, 1712428, 1713614, 1715414, 1716134, 1718510, 1719630, 1721070, 1721838, 1724218, 1725010, 1727392, 1728576, 1729824, 1731016, 1732816, 1733608, 1735996, 1736948, 1738540, 1739596, 1741988, 1742636, 1744548, 1745744, 1747216, 1748296, 1750694, 1751334, 1753392, 1754592, 1756176] 2371 1709900 = some 1756176 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_2435 : CheckedPrefix 2435 1803188 :=
  extend_prefix prefix_through_2403 (show checkRows [1757376, 1759104, 1759904, 1762200, 1763208, 1764648, 1765608, 1768018, 1768810, 1771078, 1772198, 1773254, 1774454, 1776870, 1777590, 1779910, 1780790, 1782398, 1783430, 1785852, 1786652, 1788572, 1789784, 1791400, 1792612, 1794688, 1795336, 1797256, 1798408, 1800028, 1801244, 1803188] 2403 1756176 = some 1803188 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_2467 : CheckedPrefix 2467 1851098 :=
  extend_prefix prefix_through_2435 (show checkRows [1803860, 1806296, 1807440, 1809060, 1810020, 1812460, 1813180, 1815268, 1816372, 1817668, 1818890, 1821336, 1822104, 1824444, 1825284, 1826796, 1828020, 1830240, 1831056, 1833016, 1834240, 1835536, 1836764, 1839222, 1839862, 1842194, 1843424, 1845064, 1846024, 1847816, 1848632, 1851098] 2435 1803188 = some 1851098 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_2499 : CheckedPrefix 2499 1898878 :=
  extend_prefix prefix_through_2467 (show checkRows [1852330, 1853974, 1854838, 1856950, 1857766, 1860238, 1861474, 1862674, 1863910, 1866386, 1867082, 1869458, 1870418, 1872070, 1873222, 1875502, 1876294, 1877974, 1879094, 1880750, 1881990, 1884330, 1884986, 1887378, 1888434, 1890090, 1891266, 1893258, 1894026, 1896286, 1897534, 1898878] 2467 1851098 = some 1898878 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_2531 : CheckedPrefix 2531 1948240 :=
  extend_prefix prefix_through_2499 (show checkRows [1899878, 1902278, 1903106, 1905608, 1906856, 1908184, 1909252, 1911628, 1912348, 1914652, 1915652, 1917272, 1918520, 1920668, 1921504, 1923512, 1924664, 1926340, 1927598, 1929878, 1930454, 1932974, 1934126, 1935750, 1937010, 1939010, 1939850, 1941902, 1943150, 1944830, 1945710, 1948240] 2499 1898878 = some 1948240 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_2563 : CheckedPrefix 2563 1997904 :=
  extend_prefix prefix_through_2531 (show checkRows [1949080, 1951448, 1952528, 1953776, 1955040, 1957476, 1958304, 1960842, 1961850, 1963170, 1964370, 1966912, 1967744, 1969776, 1970964, 1972656, 1973664, 1976212, 1976852, 1979402, 1980522, 1982106, 1983382, 1985110, 1985950, 1988506, 1989784, 1991488, 1992512, 1994864, 1995584, 1997904] 2531 1948240 = some 1997904 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_2595 : CheckedPrefix 2595 2047776 :=
  extend_prefix prefix_through_2563 (show checkRows [1999184, 2000480, 2001762, 2004162, 2005010, 2007206, 2008230, 2009942, 2011226, 2013686, 2014406, 2016446, 2017502, 2019218, 2020506, 2023084, 2023756, 2026220, 2027510, 2028950, 2030102, 2031942, 2032802, 2035178, 2036470, 2038194, 2039058, 2041648, 2042512, 2045104, 2046400, 2047776] 2563 1997904 = some 2047776 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_2627 : CheckedPrefix 2627 2098880 :=
  extend_prefix prefix_through_2595 (show checkRows [2048936, 2051120, 2051984, 2054448, 2055408, 2057040, 2058340, 2060788, 2061508, 2063588, 2064890, 2066450, 2067746, 2070354, 2071026, 2073258, 2074562, 2076146, 2077452, 2079540, 2080404, 2083020, 2083980, 2085708, 2086748, 2089368, 2090160, 2092680, 2093960, 2095160, 2096360, 2098880] 2595 2047776 = some 2098880 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_2659 : CheckedPrefix 2659 2150596 :=
  extend_prefix prefix_through_2627 (show checkRows [2099744, 2102124, 2103172, 2104924, 2106028, 2108660, 2109536, 2111456, 2112772, 2114524, 2115842, 2117858, 2118498, 2120982, 2122302, 2124062, 2125382, 2127406, 2128162, 2130808, 2132128, 2133892, 2134932, 2137332, 2138100, 2140368, 2141694, 2143086, 2144398, 2147054, 2147938, 2150596] 2627 2098880 = some 2150596 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_2691 : CheckedPrefix 2691 2202002 :=
  extend_prefix prefix_through_2659 (show checkRows [2151460, 2153232, 2154442, 2157104, 2157968, 2159888, 2161148, 2162660, 2163892, 2166388, 2167092, 2169762, 2171090, 2172710, 2173850, 2175970, 2176858, 2179534, 2180758, 2182414, 2183470, 2185762, 2186650, 2189332, 2190532, 2191956, 2193204, 2195890, 2196658, 2199346, 2200418, 2202002] 2659 2150596 = some 2202002 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_2723 : CheckedPrefix 2723 2255070 :=
  extend_prefix prefix_through_2691 (show checkRows [2203346, 2206038, 2206934, 2208614, 2209958, 2211638, 2212898, 2215596, 2216316, 2218908, 2220060, 2221724, 2222972, 2225132, 2225932, 2228638, 2229990, 2231502, 2232582, 2235292, 2236188, 2238900, 2240176, 2241616, 2242768, 2244928, 2245828, 2248546, 2249570, 2251382, 2252742, 2255070] 2691 2202002 = some 2255070 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_2755 : CheckedPrefix 2755 2308222 :=
  extend_prefix prefix_through_2723 (show checkRows [2255974, 2258134, 2259422, 2261222, 2262422, 2265150, 2265726, 2268456, 2269820, 2271640, 2273006, 2275190, 2276054, 2278166, 2279498, 2281138, 2282226, 2284966, 2285878, 2288398, 2289574, 2291014, 2292386, 2295026, 2295938, 2298686, 2299686, 2301246, 2302590, 2305342, 2306206, 2308222] 2723 2255070 = some 2308222 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_2787 : CheckedPrefix 2787 2361612 :=
  extend_prefix prefix_through_2755 (show checkRows [2309470, 2311306, 2312482, 2315122, 2315826, 2318326, 2319706, 2321542, 2322922, 2324794, 2325714, 2328480, 2329856, 2331536, 2332640, 2335232, 2335952, 2338620, 2339916, 2341356, 2342740, 2345516, 2346440, 2348816, 2349920, 2351756, 2353028, 2355448, 2356344, 2358568, 2359756, 2361612] 2755 2308222 = some 2361612 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_2819 : CheckedPrefix 2819 2417260 :=
  extend_prefix prefix_through_2787 (show checkRows [2362892, 2365680, 2366400, 2369190, 2370582, 2372094, 2373354, 2375370, 2376298, 2379094, 2380492, 2382352, 2383312, 2386112, 2387044, 2389846, 2391246, 2392526, 2393846, 2396246, 2397110, 2399866, 2400986, 2402858, 2404154, 2406842, 2407634, 2409882, 2411162, 2413034, 2414442, 2417260] 2787 2361612 = some 2417260 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_2851 : CheckedPrefix 2851 2471870 :=
  extend_prefix prefix_through_2819 (show checkRows [2417996, 2420156, 2421468, 2423348, 2424756, 2426996, 2427932, 2430492, 2431692, 2433452, 2434580, 2437244, 2438172, 2441004, 2442300, 2443596, 2445012, 2447848, 2448688, 2451344, 2452464, 2454356, 2455532, 2458374, 2459310, 2461582, 2463004, 2464732, 2466140, 2468300, 2469020, 2471870] 2819 2417260 = some 2471870 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_2883 : CheckedPrefix 2883 2527548 :=
  extend_prefix prefix_through_2851 (show checkRows [2473190, 2475086, 2476512, 2478792, 2479560, 2482416, 2483844, 2485748, 2486708, 2489568, 2490504, 2492952, 2494376, 2495896, 2497328, 2500088, 2501040, 2503740, 2504700, 2506380, 2507812, 2510308, 2511264, 2513464, 2514900, 2516532, 2517970, 2520848, 2521616, 2524388, 2525688, 2527548] 2851 2471870 = some 2527548 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_2915 : CheckedPrefix 2915 2583892 :=
  extend_prefix prefix_through_2883 (show checkRows [2528772, 2531076, 2531940, 2534826, 2536194, 2538102, 2539190, 2541626, 2542586, 2545206, 2546652, 2548188, 2549628, 2552524, 2553316, 2555980, 2557100, 2559032, 2560482, 2563384, 2564264, 2566232, 2567684, 2569412, 2570864, 2573772, 2574540, 2577340, 2578492, 2580432, 2581812, 2583892] 2883 2527548 = some 2583892 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_2947 : CheckedPrefix 2947 2640968 :=
  extend_prefix prefix_through_2915 (show checkRows [2584864, 2587780, 2589238, 2590894, 2592046, 2594818, 2595790, 2598598, 2599942, 2601382, 2602462, 2605388, 2606348, 2609148, 2610316, 2612268, 2613732, 2616240, 2617212, 2619556, 2621020, 2622780, 2624124, 2627062, 2627734, 2630486, 2631956, 2633900, 2635308, 2637468, 2638448, 2640968] 2915 2583892 = some 2640968 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_2979 : CheckedPrefix 2979 2698624 :=
  extend_prefix prefix_through_2947 (show checkRows [2642288, 2644252, 2645412, 2648124, 2649084, 2652036, 2653296, 2654864, 2656340, 2659296, 2660192, 2662872, 2664024, 2665680, 2667160, 2670122, 2670986, 2673354, 2674836, 2676684, 2677932, 2680900, 2681620, 2684590, 2686074, 2688054, 2689540, 2691460, 2692420, 2695156, 2696644, 2698624] 2947 2640968 = some 2698624 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_3011 : CheckedPrefix 3011 2757154 :=
  extend_prefix prefix_through_2979 (show checkRows [2699808, 2702508, 2703348, 2706156, 2707644, 2709228, 2710720, 2713576, 2714560, 2717080, 2718136, 2720128, 2721408, 2724288, 2725284, 2727676, 2728948, 2730892, 2732390, 2735388, 2736188, 2739188, 2740592, 2742032, 2743532, 2745932, 2746928, 2749808, 2751280, 2753136, 2754144, 2757154] 2979 2698624 = some 2757154 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_3043 : CheckedPrefix 3043 2816252 :=
  extend_prefix prefix_through_3011 (show checkRows [2758154, 2761014, 2762374, 2763958, 2765302, 2767882, 2768886, 2771904, 2773104, 2774976, 2776486, 2779508, 2780372, 2782572, 2783980, 2785996, 2787508, 2790292, 2791092, 2793684, 2795196, 2797212, 2798652, 2801076, 2801956, 2804992, 2806252, 2808276, 2809428, 2812468, 2813404, 2816252] 3011 2757154 = some 2816252 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_3075 : CheckedPrefix 3075 2874822 :=
  extend_prefix prefix_through_3043 (show checkRows [2817772, 2819116, 2820638, 2823398, 2824406, 2827454, 2828654, 2830670, 2831966, 2834906, 2835922, 2838130, 2839650, 2841686, 2843066, 2845442, 2846210, 2849270, 2850800, 2852840, 2854368, 2856816, 2857680, 2860746, 2862138, 2863938, 2865162, 2868114, 2869138, 2871766, 2873222, 2874822] 3043 2816252 = some 2874822 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_3107 : CheckedPrefix 3107 2935720 :=
  extend_prefix prefix_through_3075 (show checkRows [2876358, 2879238, 2880210, 2883288, 2884248, 2886120, 2887572, 2890654, 2891678, 2894142, 2895684, 2897448, 2898984, 2902072, 2902888, 2905688, 2907232, 2909292, 2910444, 2912916, 2913924, 2916840, 2918388, 2920452, 2921652, 2924304, 2925224, 2928192, 2929728, 2931312, 2932864, 2935720] 3075 2874822 = some 2935720 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_3139 : CheckedPrefix 3139 2996686 :=
  extend_prefix prefix_through_3107 (show checkRows [2936584, 2939692, 2940932, 2942852, 2944404, 2947224, 2948256, 2950368, 2951808, 2953884, 2955442, 2958560, 2959328, 2962448, 2963780, 2965856, 2967256, 2969756, 2970796, 2973812, 2975220, 2976996, 2978244, 2981244, 2982252, 2985132, 2986698, 2988138, 2989482, 2992618, 2993662, 2996686] 3107 2935720 = some 2996686 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_3171 : CheckedPrefix 3171 3057352 :=
  extend_prefix prefix_through_3139 (show checkRows [2997934, 3000022, 3001592, 3004280, 3005320, 3007624, 3008944, 3011040, 3012612, 3015648, 3016368, 3019360, 3020928, 3023028, 3024504, 3027024, 3028072, 3030472, 3032050, 3033994, 3035242, 3038266, 3039226, 3042388, 3043732, 3045412, 3046994, 3050160, 3051120, 3054288, 3055552, 3057352] 3139 2996686 = some 3057352 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_3203 : CheckedPrefix 3203 3119990 :=
  extend_prefix prefix_through_3171 (show checkRows [3058792, 3061780, 3062792, 3065312, 3066896, 3069008, 3070364, 3073084, 3073916, 3077096, 3078608, 3080728, 3082312, 3084328, 3085372, 3088558, 3090150, 3092274, 3093394, 3096584, 3097448, 3100508, 3102104, 3103784, 3105256, 3108292, 3109252, 3111988, 3113268, 3115188, 3116788, 3119990] 3171 3057352 = some 3119990 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_3235 : CheckedPrefix 3235 3182312 :=
  extend_prefix prefix_through_3203 (show checkRows [3121046, 3123606, 3124974, 3127110, 3128710, 3131918, 3132766, 3135574, 3137014, 3138742, 3140348, 3142916, 3143972, 3147188, 3148796, 3150812, 3151868, 3155088, 3156156, 3159076, 3160516, 3162196, 3163808, 3166568, 3167640, 3170868, 3172020, 3174168, 3175768, 3178888, 3179728, 3182312] 3203 3119990 = some 3182312 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_3267 : CheckedPrefix 3267 3245264 :=
  extend_prefix prefix_through_3235 (show checkRows [3183928, 3185896, 3187514, 3190634, 3191498, 3194270, 3195890, 3197914, 3199534, 3201854, 3202934, 3205974, 3207318, 3209370, 3210570, 3213820, 3214900, 3218152, 3219778, 3221218, 3222658, 3225914, 3226994, 3230252, 3231548, 3233720, 3235112, 3238112, 3239136, 3241744, 3243284, 3245264] 3235 3182312 = some 3245264 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_3299 : CheckedPrefix 3299 3309544 :=
  extend_prefix prefix_through_3267 (show checkRows [3246776, 3249572, 3250436, 3253706, 3255338, 3257518, 3259154, 3261754, 3262618, 3265754, 3267234, 3269418, 3270698, 3273770, 3274862, 3277634, 3279274, 3281002, 3282562, 3285658, 3286746, 3289386, 3290490, 3292682, 3294326, 3297494, 3298574, 3301206, 3302838, 3304710, 3306246, 3309544] 3267 3245264 = some 3309544 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_3331 : CheckedPrefix 3331 3374538 :=
  extend_prefix prefix_through_3299 (show checkRows [3310344, 3313644, 3315156, 3317352, 3318744, 3321384, 3322392, 3325698, 3327350, 3329554, 3330874, 3333394, 3334450, 3337762, 3339418, 3340954, 3342610, 3345790, 3346726, 3350044, 3351356, 3353516, 3355016, 3358338, 3359442, 3361602, 3363264, 3365480, 3367016, 3370344, 3371208, 3374538] 3299 3309544 = some 3374538 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_3363 : CheckedPrefix 3363 3439142 :=
  extend_prefix prefix_through_3331 (show checkRows [3375882, 3377882, 3379548, 3382012, 3383116, 3386336, 3388004, 3389876, 3391204, 3394276, 3395388, 3398730, 3400170, 3401946, 3403374, 3406720, 3407800, 3410936, 3412256, 3414488, 3416160, 3419028, 3420036, 3422436, 3424112, 3426344, 3427928, 3431286, 3432054, 3435414, 3437054, 3439142] 3331 3374538 = some 3439142 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_3395 : CheckedPrefix 3395 3504758 :=
  extend_prefix prefix_through_3363 (show checkRows [3440766, 3443454, 3444414, 3447006, 3448686, 3450930, 3452274, 3455644, 3456764, 3460136, 3461576, 3463376, 3465056, 3468116, 3469240, 3472480, 3473728, 3475576, 3477160, 3480328, 3481432, 3484136, 3485828, 3488084, 3489404, 3492792, 3493688, 3497078, 3498742, 3500758, 3502454, 3504758] 3363 3439142 = some 3504758 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_3427 : CheckedPrefix 3427 3571226 :=
  extend_prefix prefix_through_3395 (show checkRows [3505886, 3509162, 3510860, 3512900, 3514180, 3517384, 3518356, 3521636, 3523220, 3525028, 3526588, 3529994, 3531114, 3534030, 3535230, 3537498, 3539202, 3542614, 3543750, 3546478, 3547918, 3550030, 3551738, 3554882, 3555746, 3558846, 3560470, 3562414, 3564110, 3566830, 3567970, 3571226] 3395 3504758 = some 3571226 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_3459 : CheckedPrefix 3459 3637648 :=
  extend_prefix prefix_through_3427 (show checkRows [3572938, 3575206, 3576382, 3579694, 3580654, 3584086, 3585686, 3587510, 3589226, 3592166, 3593306, 3596546, 3597890, 3600050, 3601770, 3604890, 3605850, 3608346, 3610068, 3612360, 3614080, 3617528, 3618408, 3621096, 3622820, 3625120, 3626680, 3629440, 3630592, 3634048, 3635344, 3637648] 3427 3571226 = some 3637648 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_3491 : CheckedPrefix 3491 3706032 :=
  extend_prefix prefix_through_3459 (show checkRows [3639024, 3642484, 3643636, 3647098, 3648826, 3650266, 3651998, 3655464, 3656552, 3660020, 3661404, 3663516, 3664956, 3668256, 3669408, 3672168, 3673728, 3675888, 3677544, 3680484, 3681380, 3684802, 3686542, 3688810, 3690394, 3692954, 3693938, 3697098, 3698826, 3701150, 3702542, 3706032] 3459 3637648 = some 3706032 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_3523 : CheckedPrefix 3523 3773976 :=
  extend_prefix prefix_through_3491 (show checkRows [3707184, 3710172, 3711918, 3713774, 3715358, 3718574, 3719614, 3723112, 3724312, 3726640, 3728272, 3731632, 3732784, 3735584, 3737336, 3739328, 3741080, 3744160, 3745024, 3748534, 3750286, 3752626, 3754126, 3756718, 3757886, 3761402, 3763160, 3765272, 3766552, 3769564, 3770736, 3773976] 3491 3706032 = some 3773976 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_3555 : CheckedPrefix 3555 3842342 :=
  extend_prefix prefix_through_3523 (show checkRows [3775736, 3777576, 3779256, 3782782, 3783790, 3787318, 3788726, 3790846, 3792610, 3796142, 3797222, 3799622, 3801158, 3803498, 3805178, 3808716, 3809644, 3813184, 3814504, 3816864, 3818632, 3821464, 3822640, 3826186, 3827958, 3829830, 3831230, 3834662, 3835814, 3838694, 3840470, 3842342] 3523 3773976 = some 3842342 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_3587 : CheckedPrefix 3587 3912704 :=
  extend_prefix prefix_through_3555 (show checkRows [3843854, 3847410, 3848594, 3852152, 3853560, 3855932, 3857564, 3860612, 3861692, 3864332, 3866114, 3868354, 3870130, 3873574, 3874342, 3877912, 3879568, 3881944, 3883730, 3886130, 3887314, 3890338, 3892126, 3894510, 3895934, 3899514, 3900702, 3904284, 3905820, 3907724, 3909344, 3912704] 3555 3842342 = some 3912704 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_3619 : CheckedPrefix 3619 3982642 :=
  extend_prefix prefix_through_3587 (show checkRows [3913760, 3917216, 3918648, 3920592, 3922384, 3925976, 3927172, 3930044, 3931724, 3933884, 3935420, 3938900, 3939860, 3943172, 3944972, 3947372, 3949036, 3951484, 3952684, 3956290, 3957890, 3960290, 3961658, 3965090, 3966098, 3969710, 3971366, 3973286, 3975078, 3978694, 3979882, 3982642] 3587 3912704 = some 3982642 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_3651 : CheckedPrefix 3651 4053172 :=
  extend_prefix prefix_through_3619 (show checkRows [3984082, 3986322, 3988132, 3991754, 3992954, 3995754, 3997266, 3999426, 4001238, 4004658, 4005538, 4009168, 4010976, 4013040, 4014756, 4017660, 4018860, 4022496, 4024192, 4026616, 4027768, 4031068, 4032280, 4035922, 4037742, 4039686, 4041508, 4044628, 4045780, 4049300, 4050740, 4053172] 3619 3982642 = some 4053172 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_3683 : CheckedPrefix 3683 4125150 :=
  extend_prefix prefix_through_3651 (show checkRows [4054812, 4058172, 4059180, 4061868, 4063692, 4065980, 4067720, 4071378, 4072338, 4075470, 4077300, 4079460, 4081284, 4084212, 4085316, 4088772, 4090332, 4092776, 4094240, 4097910, 4099062, 4102734, 4104394, 4106074, 4107910, 4111586, 4112810, 4116194, 4117602, 4120050, 4121622, 4125150] 3651 4053172 = some 4125150 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_3715 : CheckedPrefix 3715 4196724 :=
  extend_prefix prefix_through_3683 (show checkRows [4126374, 4129014, 4130742, 4133198, 4135038, 4137918, 4138878, 4142568, 4144248, 4146708, 4148554, 4151506, 4152466, 4156162, 4157968, 4160416, 4161856, 4165556, 4166788, 4169824, 4171672, 4173400, 4175128, 4178488, 4179712, 4183420, 4184668, 4187140, 4188932, 4192520, 4193756, 4196724] 3683 4125150 = some 4196724 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_3747 : CheckedPrefix 3747 4268738 :=
  extend_prefix prefix_through_3715 (show checkRows [4198580, 4200668, 4202228, 4205946, 4206906, 4210566, 4212426, 4214730, 4216242, 4219202, 4220390, 4224116, 4225972, 4228212, 4229700, 4232580, 4233820, 4237552, 4239418, 4241386, 4243250, 4246850, 4247906, 4251644, 4252924, 4255276, 4257146, 4260674, 4261826, 4264370, 4266242, 4268738] 3715 4196724 = some 4268738 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_3779 : CheckedPrefix 3779 4342908 :=
  extend_prefix prefix_through_3747 (show checkRows [4270610, 4274174, 4275174, 4278474, 4280058, 4282542, 4284418, 4287418, 4288666, 4291930, 4293808, 4295944, 4297416, 4301176, 4302256, 4305896, 4307776, 4309776, 4311384, 4315150, 4316398, 4320166, 4321510, 4324018, 4325778, 4328718, 4329870, 4332870, 4334726, 4337242, 4339130, 4342908] 3747 4268738 = some 4342908 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_3811 : CheckedPrefix 3811 4416494 :=
  extend_prefix prefix_through_3779 (show checkRows [4343772, 4347336, 4349136, 4351440, 4353120, 4356144, 4357404, 4360644, 4362536, 4365056, 4366568, 4370120, 4371368, 4375160, 4376780, 4378540, 4380268, 4384064, 4385324, 4388964, 4390404, 4392564, 4394464, 4398266, 4399530, 4402570, 4404290, 4406774, 4408310, 4411814, 4412822, 4416494] 3779 4342908 = some 4416494 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_3843 : CheckedPrefix 3843 4490146 :=
  extend_prefix prefix_through_3811 (show checkRows [4418398, 4420798, 4422704, 4425296, 4426544, 4430004, 4431808, 4434184, 4435704, 4439524, 4440532, 4444354, 4446258, 4448178, 4450090, 4453786, 4454906, 4458182, 4459710, 4462262, 4464174, 4468006, 4469266, 4472050, 4473682, 4476238, 4478038, 4481518, 4482542, 4486194, 4487986, 4490146] 3811 4416494 = some 4490146 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_3875 : CheckedPrefix 3875 4565618 :=
  extend_prefix prefix_through_3843 (show checkRows [4492006, 4495078, 4496358, 4500204, 4501932, 4504496, 4505696, 4509546, 4510818, 4514670, 4516510, 4518558, 4520478, 4523502, 4524786, 4528402, 4529938, 4532098, 4534028, 4537890, 4538946, 4542034, 4543966, 4546542, 4548474, 4552218, 4553226, 4556502, 4558262, 4560842, 4562618, 4565618] 3843 4490146 = some 4565618 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_3907 : CheckedPrefix 3907 4641538 :=
  extend_prefix prefix_through_3875 (show checkRows [4566770, 4570646, 4572302, 4574882, 4576418, 4580298, 4581590, 4585110, 4587050, 4588778, 4590626, 4594058, 4595354, 4599242, 4600794, 4603386, 4605042, 4608690, 4609850, 4612730, 4614674, 4617266, 4619214, 4622550, 4623510, 4627282, 4629232, 4631832, 4633752, 4636552, 4637632, 4641538] 3875 4565618 = some 4641538 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_3939 : CheckedPrefix 3939 4717630 :=
  extend_prefix prefix_through_3907 (show checkRows [4643490, 4646094, 4647502, 4651412, 4652708, 4655732, 4657568, 4659584, 4661344, 4665260, 4666564, 4670482, 4671826, 4674438, 4676310, 4680232, 4681528, 4684648, 4686448, 4688368, 4690328, 4694256, 4695296, 4699226, 4701190, 4703566, 4705246, 4708390, 4709670, 4713450, 4715230, 4717630] 3907 4641538 = some 4717630 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_3971 : CheckedPrefix 3971 4794666 :=
  extend_prefix prefix_through_3939 (show checkRows [4719198, 4722570, 4723866, 4727808, 4729600, 4731696, 4733668, 4737614, 4738718, 4742298, 4743858, 4746486, 4748214, 4752042, 4753358, 4756046, 4757894, 4760530, 4762508, 4766324, 4767284, 4770996, 4772688, 4775328, 4777308, 4780188, 4781508, 4785474, 4787394, 4789662, 4791246, 4794666] 3939 4717630 = some 4794666 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_4003 : CheckedPrefix 4003 4872836 :=
  extend_prefix prefix_through_3971 (show checkRows [4795986, 4799794, 4801780, 4803860, 4805540, 4809380, 4810532, 4814316, 4815900, 4818552, 4820352, 4823760, 4825072, 4828256, 4830248, 4832900, 4834892, 4838880, 4839744, 4843416, 4845408, 4847828, 4849824, 4852768, 4854064, 4857484, 4859482, 4862002, 4863602, 4867602, 4868834, 4872836] 3971 4794666 = some 4872836 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_4035 : CheckedPrefix 4035 4950106 :=
  extend_prefix prefix_through_4003 (show checkRows [4874276, 4876388, 4878390, 4882396, 4883724, 4887504, 4889104, 4891384, 4893240, 4897252, 4898584, 4901464, 4903464, 4905912, 4907592, 4911610, 4912666, 4916686, 4918696, 4921360, 4923368, 4926008, 4927208, 4931234, 4933106, 4935602, 4937042, 4940906, 4942058, 4945946, 4947962, 4950106] 4003 4872836 = some 4950106 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_4067 : CheckedPrefix 4067 5029446 :=
  extend_prefix prefix_through_4035 (show checkRows [4952122, 4955782, 4957126, 4960582, 4962182, 4964870, 4966802, 4970522, 4971866, 4975098, 4976730, 4979250, 4981010, 4985058, 4986138, 4990188, 4992212, 4994516, 4996542, 4999782, 5001030, 5005086, 5007114, 5009514, 5010858, 5014758, 5016110, 5019918, 5021934, 5024094, 5026002, 5029446] 4035 4950106 = some 5029446 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_4099 : CheckedPrefix 4099 5109322 :=
  extend_prefix prefix_through_4067 (show checkRows [5030790, 5034534, 5035974, 5038526, 5040558, 5044630, 5045782, 5049022, 5051058, 5053758, 5055796, 5059874, 5060898, 5064018, 5065890, 5068610, 5070650, 5073674, 5075030, 5078990, 5080718, 5083294, 5084926, 5089016, 5090216, 5094308, 5096244, 5097972, 5100020, 5103860, 5105224, 5109322] 4067 5029446 = some 5109322 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_4131 : CheckedPrefix 4131 5188368 :=
  extend_prefix prefix_through_4099 (show checkRows [5110922, 5113654, 5115406, 5119126, 5120422, 5123702, 5125754, 5128418, 5130290, 5133806, 5134894, 5139004, 5141052, 5143788, 5145548, 5148836, 5150012, 5153928, 5155888, 5158632, 5160264, 5164056, 5165424, 5168664, 5170724, 5172724, 5174786, 5178912, 5180256, 5184384, 5185776, 5188368] 4099 5109322 = some 5188368 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_4163 : CheckedPrefix 4163 5270280 :=
  extend_prefix prefix_through_4131 (show checkRows [5190432, 5194564, 5195812, 5199116, 5200956, 5203308, 5205376, 5209514, 5210570, 5214570, 5216514, 5219274, 5221002, 5224314, 5225694, 5229054, 5230974, 5233734, 5235374, 5238926, 5240302, 5244454, 5246434, 5248642, 5250718, 5254874, 5255954, 5260112, 5261648, 5264240, 5266320, 5270280] 4131 5188368 = some 5270280 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_4195 : CheckedPrefix 4195 5350656 :=
  extend_prefix prefix_through_4163 (show checkRows [5271664, 5274352, 5276434, 5279206, 5281286, 5285066, 5286170, 5290202, 5291978, 5294522, 5296608, 5299928, 5301272, 5305448, 5307536, 5309912, 5311352, 5315384, 5316664, 5320712, 5322800, 5324960, 5326544, 5330600, 5331992, 5336052, 5337724, 5340244, 5342324, 5345912, 5347304, 5350656] 4163 5270280 = some 5350656 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_4227 : CheckedPrefix 4227 5432276 :=
  extend_prefix prefix_through_4195 (show checkRows [5352752, 5355548, 5357646, 5361102, 5362062, 5366262, 5368162, 5370958, 5373058, 5376306, 5377706, 5381306, 5383402, 5386042, 5387722, 5391932, 5393228, 5397048, 5398812, 5401052, 5402972, 5407188, 5408484, 5412702, 5414382, 5416758, 5418868, 5422948, 5424228, 5427348, 5429460, 5432276] 4195 5350656 = some 5432276 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_4259 : CheckedPrefix 4259 5515634 :=
  extend_prefix prefix_through_4227 (show checkRows [5434076, 5438304, 5439408, 5443638, 5445662, 5448286, 5450302, 5452942, 5454350, 5458346, 5460290, 5463098, 5464762, 5469002, 5470202, 5474444, 5476564, 5478820, 5480740, 5484820, 5486212, 5489848, 5491448, 5494040, 5496164, 5500416, 5501832, 5505000, 5506728, 5509248, 5511376, 5515634] 4227 5432276 = some 5515634 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_4291 : CheckedPrefix 4291 5598902 :=
  extend_prefix prefix_through_4259 (show checkRows [5516754, 5521014, 5523144, 5525496, 5527416, 5530824, 5532228, 5536228, 5538148, 5540992, 5542432, 5546702, 5548110, 5552382, 5554518, 5556678, 5558814, 5562126, 5563446, 5567326, 5569022, 5571874, 5574014, 5578296, 5579448, 5582872, 5585014, 5587870, 5589982, 5594270, 5595230, 5598902] 4259 5515634 = some 5598902 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_4323 : CheckedPrefix 4323 5681978 :=
  extend_prefix prefix_through_4291 (show checkRows [5600918, 5603726, 5605742, 5609174, 5610598, 5614894, 5616730, 5619594, 5621274, 5624794, 5626222, 5630182, 5632326, 5634246, 5636398, 5640574, 5642006, 5646146, 5647866, 5650734, 5652414, 5656482, 5657918, 5661366, 5663334, 5666210, 5668226, 5671922, 5673074, 5677218, 5679378, 5681978] 4291 5598902 = some 5681978 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_4355 : CheckedPrefix 4355 5766418 :=
  extend_prefix prefix_through_4323 (show checkRows [5684002, 5687442, 5688666, 5692992, 5695152, 5697744, 5699472, 5703672, 5705040, 5708748, 5710708, 5712884, 5715044, 5719380, 5720820, 5725158, 5726598, 5729490, 5731482, 5735682, 5737122, 5740242, 5742322, 5744698, 5746870, 5751218, 5752338, 5756442, 5758490, 5761390, 5763250, 5766418] 4323 5681978 = some 5766418 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_4387 : CheckedPrefix 4387 5852068 :=
  extend_prefix prefix_through_4355 (show checkRows [5767738, 5772094, 5774272, 5777176, 5778904, 5782600, 5784052, 5788414, 5790594, 5792898, 5794986, 5798946, 5800098, 5804194, 5805778, 5808538, 5810722, 5815094, 5816552, 5819552, 5821736, 5824652, 5826632, 5830832, 5831984, 5836016, 5837888, 5840804, 5842980, 5846484, 5847828, 5852068] 4355 5766418 = some 5852068 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_4419 : CheckedPrefix 4419 5937088 :=
  extend_prefix prefix_through_4387 (show checkRows [5854260, 5856420, 5858172, 5862562, 5864002, 5868182, 5870210, 5872546, 5874418, 5878814, 5880278, 5884542, 5886142, 5889058, 5891158, 5894614, 5896078, 5899598, 5901800, 5904488, 5906504, 5910912, 5911920, 5915920, 5918124, 5921064, 5923270, 5926798, 5928206, 5931986, 5934148, 5937088] 4387 5852068 = some 5937088 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_4451 : CheckedPrefix 4451 6024150 :=
  extend_prefix prefix_through_4419 (show checkRows [5938624, 5943044, 5944364, 5948786, 5950658, 5952978, 5955190, 5959366, 5960806, 5965090, 5966858, 5969378, 5971586, 5975186, 5976662, 5980206, 5982422, 5985110, 5987006, 5991230, 5992382, 5996822, 5999042, 6002002, 6004002, 6007026, 6008322, 6012768, 6014976, 6017940, 6019700, 6024150] 4419 5937088 = some 6024150 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_4483 : CheckedPrefix 4483 6111284 :=
  extend_prefix prefix_through_4451 (show checkRows [6025398, 6029718, 6031798, 6033958, 6036182, 6040638, 6042122, 6045650, 6047426, 6050398, 6052510, 6056972, 6058412, 6061724, 6063404, 6066380, 6068612, 6072932, 6074116, 6078308, 6080324, 6082844, 6085080, 6088640, 6090128, 6094088, 6096326, 6099310, 6100846, 6105326, 6106802, 6111284] 4451 6024150 = some 6111284 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_4515 : CheckedPrefix 4515 6197236 :=
  extend_prefix prefix_through_4483 (show checkRows [6113372, 6115484, 6117726, 6121566, 6122846, 6127268, 6129060, 6132048, 6134292, 6138784, 6140056, 6143416, 6145656, 6148652, 6150716, 6154796, 6155996, 6159848, 6162098, 6164906, 6167154, 6170482, 6171982, 6176488, 6178336, 6181324, 6182924, 6187076, 6188548, 6193060, 6195220, 6197236] 4483 6111284 = some 6197236 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_4547 : CheckedPrefix 4547 6286596 :=
  extend_prefix prefix_through_4515 (show checkRows [6199492, 6204008, 6205508, 6210026, 6211818, 6214538, 6216266, 6220788, 6222132, 6225732, 6227892, 6230904, 6233160, 6237036, 6238236, 6242548, 6244588, 6247608, 6249874, 6253498, 6254794, 6258970, 6261238, 6264054, 6265862, 6270146, 6271658, 6275138, 6277378, 6279778, 6282050, 6286596] 4515 6197236 = some 6286596 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_4579 : CheckedPrefix 4579 6375356 :=
  extend_prefix prefix_through_4547 (show checkRows [6288108, 6292656, 6294096, 6296976, 6299248, 6303616, 6304936, 6308576, 6310688, 6313208, 6315392, 6319808, 6320960, 6325520, 6327800, 6330608, 6332552, 6335832, 6337352, 6341918, 6344198, 6347242, 6349066, 6352978, 6354490, 6358778, 6361064, 6363464, 6365384, 6369740, 6371036, 6375356] 4547 6286596 = some 6375356 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_4611 : CheckedPrefix 4611 6464130 :=
  extend_prefix prefix_through_4579 (show checkRows [6377180, 6380228, 6382412, 6386994, 6388514, 6391634, 6393926, 6396686, 6398846, 6403070, 6404222, 6408812, 6410732, 6413792, 6416088, 6419760, 6421288, 6425884, 6427864, 6430456, 6432216, 6436668, 6438060, 6442662, 6444962, 6447410, 6449342, 6453662, 6455198, 6459378, 6461218, 6464130] 4579 6375356 = some 6464130 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_4643 : CheckedPrefix 4643 6554816 :=
  extend_prefix prefix_through_4611 (show checkRows [6466434, 6470382, 6471918, 6475278, 6477582, 6480498, 6482806, 6487246, 6488206, 6492826, 6495136, 6498040, 6500216, 6503816, 6505352, 6509312, 6511424, 6514508, 6516356, 6520556, 6522092, 6526572, 6528552, 6531000, 6533160, 6537796, 6539340, 6543978, 6545770, 6548074, 6550174, 6554816] 4611 6464130 = some 6554816 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_4675 : CheckedPrefix 4675 6644868 :=
  extend_prefix prefix_through_4643 (show checkRows [6556328, 6560040, 6562240, 6565336, 6567304, 6571952, 6573152, 6577802, 6580126, 6582886, 6585022, 6588046, 6589582, 6594238, 6596414, 6599518, 6601374, 6605898, 6607194, 6611856, 6613936, 6616416, 6618748, 6623044, 6624596, 6628292, 6630156, 6633252, 6635556, 6640228, 6641668, 6644868] 4643 6554816 = some 6644868 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_4707 : CheckedPrefix 4707 6736164 :=
  extend_prefix prefix_through_4675 (show checkRows [6646860, 6649976, 6652314, 6656992, 6658144, 6662644, 6664984, 6667648, 6669988, 6673732, 6675132, 6679668, 6682004, 6685124, 6686708, 6691398, 6692806, 6696910, 6699256, 6701752, 6704096, 6707696, 6709208, 6713744, 6715584, 6718716, 6721066, 6725768, 6727112, 6730872, 6733032, 6736164] 4675 6644868 = some 6736164 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_4739 : CheckedPrefix 4739 6828730 :=
  extend_prefix prefix_through_4707 (show checkRows [6738284, 6742700, 6743948, 6747980, 6750140, 6753280, 6755636, 6759156, 6760716, 6765292, 6767308, 6769948, 6771804, 6776524, 6778096, 6782818, 6785178, 6787338, 6789546, 6794082, 6795650, 6800378, 6802058, 6805010, 6806882, 6811614, 6813186, 6816970, 6819274, 6822430, 6824674, 6828730] 4707 6736164 = some 6828730 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_4771 : CheckedPrefix 4771 6921082 :=
  extend_prefix prefix_through_4739 (show checkRows [6829978, 6834278, 6836648, 6839528, 6841896, 6845352, 6846696, 6851296, 6853668, 6856832, 6858632, 6863382, 6864822, 6868854, 6871230, 6873758, 6875998, 6880618, 6882058, 6886816, 6888352, 6891388, 6893768, 6898088, 6899672, 6903480, 6905862, 6908574, 6910942, 6915442, 6916690, 6921082] 4739 6828730 = some 6921082 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_4803 : CheckedPrefix 4803 7014256 :=
  extend_prefix prefix_through_4771 (show checkRows [6923466, 6926490, 6928290, 6932090, 6933674, 6938154, 6940542, 6943674, 6945578, 6949670, 6951262, 6956044, 6958156, 6960396, 6962788, 6967574, 6968870, 6973658, 6975570, 6978762, 6981154, 6985946, 6987418, 6990682, 6992842, 6995722, 6998120, 7002918, 7004198, 7008998, 7011056, 7014256] 4771 6921082 = some 7014256 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_4835 : CheckedPrefix 4835 7108084 :=
  extend_prefix prefix_through_4803 (show checkRows [7016656, 7020376, 7021960, 7025920, 7028320, 7031056, 7032784, 7037296, 7038896, 7043708, 7046004, 7048548, 7050564, 7055380, 7056820, 7061500, 7063420, 7066632, 7069042, 7072786, 7074370, 7078210, 7080478, 7083694, 7085934, 7090314, 7091370, 7096200, 7098600, 7101804, 7104220, 7108084] 4803 7014256 = some 7108084 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_4867 : CheckedPrefix 4867 7202102 :=
  extend_prefix prefix_through_4835 (show checkRows [7109524, 7113664, 7115984, 7119208, 7120968, 7125660, 7127268, 7131916, 7133980, 7136284, 7138706, 7143386, 7144986, 7149450, 7151370, 7153890, 7156314, 7160934, 7162550, 7166430, 7168854, 7172090, 7174166, 7178870, 7180166, 7185026, 7186946, 7190186, 7192490, 7195802, 7197422, 7202102] 4835 7108084 = some 7202102 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_4899 : CheckedPrefix 4899 7296754 :=
  extend_prefix prefix_through_4867 (show checkRows [7204534, 7207774, 7209718, 7214588, 7215932, 7220352, 7222788, 7225188, 7227476, 7232352, 7233972, 7237812, 7239732, 7242984, 7245424, 7250032, 7251472, 7255376, 7257464, 7260704, 7262912, 7267800, 7269096, 7273848, 7276292, 7279076, 7281522, 7285042, 7286578, 7291334, 7293674, 7296754] 4867 7202102 = some 7296754 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_4931 : CheckedPrefix 4931 7392630 :=
  extend_prefix prefix_through_4899 (show checkRows [7298434, 7302802, 7304314, 7309216, 7311664, 7314256, 7316476, 7320676, 7322308, 7327216, 7329176, 7332448, 7334896, 7339520, 7340816, 7344744, 7347200, 7350160, 7352618, 7357536, 7358816, 7362704, 7365036, 7368312, 7370772, 7374692, 7376332, 7380868, 7382788, 7385908, 7387700, 7392630] 4899 7296754 = some 7392630 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_4963 : CheckedPrefix 4963 7489008 :=
  extend_prefix prefix_through_4931 (show checkRows [7394262, 7399194, 7401660, 7403868, 7406332, 7411268, 7412912, 7417392, 7419120, 7422360, 7424472, 7429414, 7431046, 7434742, 7437214, 7440286, 7442758, 7446958, 7448158, 7453108, 7455580, 7458604, 7461080, 7465040, 7466432, 7471388, 7473764, 7476788, 7478708, 7483108, 7484760, 7489008] 4931 7392630 = some 7489008 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_4995 : CheckedPrefix 4995 7584904 :=
  extend_prefix prefix_through_4963 (show checkRows [7491312, 7493952, 7496232, 7501198, 7502782, 7507750, 7509430, 7512742, 7514982, 7519954, 7521610, 7525570, 7528050, 7530858, 7533198, 7537782, 7539094, 7543766, 7546158, 7549158, 7551270, 7555254, 7556910, 7561896, 7564248, 7567572, 7569564, 7573524, 7575060, 7580052, 7582312, 7584904] 4963 7489008 = some 7584904 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_5027 : CheckedPrefix 5027 7683890 :=
  extend_prefix prefix_through_4995 (show checkRows [7587400, 7592116, 7593460, 7598458, 7600458, 7603790, 7606190, 7611192, 7612848, 7615728, 7618230, 7621566, 7624062, 7629070, 7630398, 7635408, 7637544, 7640880, 7643256, 7646968, 7648408, 7653224, 7655528, 7658384, 7660384, 7665404, 7667024, 7672046, 7674542, 7677182, 7679330, 7683890] 4995 7584904 = some 7683890 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_5059 : CheckedPrefix 5059 7782290 :=
  extend_prefix prefix_through_5027 (show checkRows [7685562, 7690438, 7692446, 7695470, 7697774, 7702082, 7703758, 7707502, 7710018, 7713186, 7715466, 7720504, 7721656, 7726626, 7729146, 7732426, 7734730, 7738762, 7740386, 7744670, 7747190, 7750070, 7752070, 7757120, 7758800, 7763660, 7765712, 7768400, 7770896, 7775552, 7777232, 7782290] 5027 7683890 = some 7782290 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_5091 : CheckedPrefix 5091 7879698 :=
  extend_prefix prefix_through_5059 (show checkRows [7784050, 7786930, 7789460, 7794380, 7796060, 7800108, 7802476, 7805848, 7808008, 7812904, 7814152, 7818752, 7821280, 7824448, 7826884, 7830244, 7831900, 7836976, 7839514, 7842898, 7844914, 7849994, 7851314, 7855538, 7857938, 7860626, 7863168, 7868254, 7869918, 7874274, 7876306, 7879698] 5059 7782290 = some 7879698 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_5123 : CheckedPrefix 5123 7980530 :=
  extend_prefix prefix_through_5091 (show checkRows [7882074, 7886694, 7888386, 7892458, 7894474, 7897870, 7900418, 7905516, 7906796, 7911896, 7914446, 7917362, 7919602, 7923682, 7925266, 7930372, 7932924, 7936044, 7937772, 7942596, 7944276, 7949388, 7951944, 7954344, 7956900, 7960932, 7962636, 7967754, 7969802, 7973210, 7975562, 7980530] 5091 7879698 = some 7980530 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_5155 : CheckedPrefix 5155 8079652 :=
  extend_prefix prefix_through_5123 (show checkRows [7981970, 7985970, 7988290, 7991706, 7994266, 7999150, 8000446, 8004838, 8007402, 8010650, 8013050, 8016794, 8018490, 8023150, 8025346, 8028766, 8030814, 8035806, 8037518, 8042486, 8045054, 8047406, 8049866, 8055012, 8056452, 8061312, 8063352, 8066552, 8068664, 8073816, 8075532, 8079652] 5123 7980530 = some 8079652 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_5187 : CheckedPrefix 5187 8179118 :=
  extend_prefix prefix_through_5155 (show checkRows [8082228, 8085648, 8088226, 8092186, 8093530, 8098282, 8100746, 8104186, 8106766, 8110894, 8112334, 8117500, 8119804, 8123248, 8125088, 8130258, 8131978, 8136406, 8138782, 8141422, 8144006, 8148986, 8150710, 8155888, 8157616, 8160736, 8163326, 8168366, 8170094, 8173934, 8176526, 8179118] 5155 8079652 = some 8179118 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_5219 : CheckedPrefix 5219 8281810 :=
  extend_prefix prefix_through_5187 (show checkRows [8181710, 8186898, 8188274, 8193258, 8195578, 8199034, 8201218, 8205370, 8207098, 8212294, 8214758, 8218222, 8220142, 8224594, 8226226, 8230846, 8233446, 8236214, 8238662, 8243702, 8245142, 8250350, 8252430, 8255886, 8258490, 8263290, 8264850, 8268402, 8270994, 8274306, 8276914, 8281810] 5187 8179118 = some 8281810 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_5251 : CheckedPrefix 5251 8383626 :=
  extend_prefix prefix_through_5219 (show checkRows [8283154, 8288126, 8290358, 8293838, 8296446, 8300046, 8301630, 8306856, 8309468, 8312420, 8314508, 8319738, 8321466, 8326698, 8329314, 8332098, 8334018, 8339254, 8340982, 8345662, 8347742, 8351234, 8353854, 8358306, 8359890, 8364082, 8366602, 8369722, 8372282, 8377322, 8378522, 8383626] 5219 8281810 = some 8383626 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_5283 : CheckedPrefix 5283 8485960 :=
  extend_prefix prefix_through_5251 (show checkRows [8386026, 8389290, 8391810, 8396010, 8397738, 8402238, 8404618, 8408122, 8410218, 8415478, 8417230, 8422198, 8424406, 8426998, 8429630, 8434646, 8436398, 8441178, 8443098, 8446098, 8448730, 8454002, 8455754, 8459954, 8462590, 8466106, 8468122, 8473400, 8474680, 8479960, 8482444, 8485960] 5251 8383626 = some 8485960 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_5315 : CheckedPrefix 5315 8588720 :=
  extend_prefix prefix_through_5283 (show checkRows [8488600, 8492200, 8493960, 8498920, 8501560, 8504920, 8506944, 8511264, 8512776, 8517924, 8520570, 8523386, 8526026, 8531322, 8533086, 8537622, 8539702, 8542942, 8545342, 8550644, 8552180, 8556420, 8558688, 8562048, 8564700, 8570008, 8571400, 8576552, 8579176, 8581816, 8584472, 8588720] 5283 8485960 = some 8588720 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_5347 : CheckedPrefix 5347 8692810 :=
  extend_prefix prefix_through_5315 (show checkRows [8590488, 8595384, 8598042, 8601570, 8603298, 8608290, 8610062, 8615384, 8617804, 8620604, 8623266, 8627826, 8629554, 8634810, 8636730, 8640282, 8642802, 8648134, 8649646, 8653486, 8655950, 8659502, 8661998, 8667038, 8668446, 8672982, 8675652, 8678916, 8681572, 8685844, 8687464, 8692810] 5315 8588720 = some 8692810 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_5379 : CheckedPrefix 5379 8796036 :=
  extend_prefix prefix_through_5347 (show checkRows [8695090, 8698654, 8700774, 8706124, 8707900, 8713100, 8715776, 8718080, 8720528, 8725388, 8727044, 8732148, 8734260, 8737832, 8740124, 8745284, 8747060, 8751092, 8753774, 8757350, 8759750, 8763926, 8765350, 8770550, 8773046, 8776610, 8779296, 8783496, 8785032, 8790108, 8792796, 8796036] 5347 8692810 = some 8796036 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_5411 : CheckedPrefix 5411 8901724 :=
  extend_prefix prefix_through_5379 (show checkRows [8798180, 8803560, 8805144, 8809752, 8812440, 8815304, 8817996, 8823382, 8825174, 8830230, 8831910, 8835498, 8838186, 8843578, 8845258, 8849194, 8851714, 8854786, 8857484, 8862882, 8864322, 8869222, 8871814, 8875414, 8877718, 8881766, 8883430, 8888836, 8891332, 8894932, 8897092, 8901724] 5379 8796036 = some 8901724 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_5443 : CheckedPrefix 5443 9008408 :=
  extend_prefix prefix_through_5411 (show checkRows [8903324, 8908736, 8911442, 8914178, 8916882, 8922298, 8923810, 8929228, 8931388, 8934700, 8937410, 8941890, 8943682, 8947282, 8949994, 8953558, 8956110, 8961390, 8962830, 8968260, 8970564, 8974184, 8976344, 8980688, 8982488, 8987924, 8990642, 8993666, 8995714, 9001154, 9002966, 9008408] 5411 8901724 = some 9008408 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_5475 : CheckedPrefix 5475 9112556 :=
  extend_prefix prefix_through_5443 (show checkRows [9011128, 9013768, 9016096, 9021112, 9022920, 9028368, 9030528, 9033960, 9036536, 9040856, 9042656, 9047016, 9049416, 9052808, 9055536, 9060840, 9061992, 9067284, 9070014, 9073650, 9076378, 9080746, 9082566, 9086766, 9089498, 9093142, 9095326, 9100796, 9102524, 9107564, 9109676, 9112556] 5443 9008408 = some 9112556 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_5507 : CheckedPrefix 5507 9221456 :=
  extend_prefix prefix_through_5475 (show checkRows [9115220, 9120696, 9122336, 9127814, 9129990, 9133014, 9135754, 9141236, 9143060, 9147444, 9149964, 9153444, 9155796, 9160776, 9162216, 9167112, 9169856, 9173516, 9176156, 9179900, 9181724, 9186960, 9189708, 9193020, 9195020, 9200520, 9202080, 9207582, 9210270, 9213198, 9215950, 9221456] 5475 9112556 = some 9221456 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_5539 : CheckedPrefix 5539 9328600 :=
  extend_prefix prefix_through_5507 (show checkRows [9223184, 9227900, 9229916, 9233236, 9235732, 9241060, 9242896, 9247304, 9249656, 9253328, 9255968, 9261486, 9262894, 9268414, 9270914, 9274058, 9276818, 9280658, 9282494, 9288020, 9290780, 9294236, 9296108, 9301638, 9303478, 9308498, 9311264, 9314144, 9316896, 9321600, 9323280, 9328600] 5507 9221456 = some 9328600 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_5571 : CheckedPrefix 5571 9435718 :=
  extend_prefix prefix_through_5539 (show checkRows [9330808, 9334500, 9337092, 9342372, 9343812, 9348244, 9350912, 9354524, 9357116, 9362456, 9363896, 9368216, 9370984, 9374680, 9377456, 9381456, 9383304, 9388860, 9391236, 9394692, 9396900, 9402312, 9404148, 9409710, 9412254, 9414750, 9417170, 9422426, 9424218, 9429786, 9432010, 9435718] 5539 9328600 = some 9435718 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_5603 : CheckedPrefix 5603 9545354 :=
  extend_prefix prefix_through_5571 (show checkRows [9438094, 9443666, 9445522, 9449962, 9452522, 9455642, 9458430, 9463206, 9464646, 9470226, 9473016, 9476736, 9479520, 9483984, 9485496, 9490896, 9493416, 9496980, 9498996, 9504586, 9506442, 9510858, 9513654, 9516630, 9519426, 9524802, 9526662, 9531742, 9533662, 9537394, 9540194, 9545354] 5571 9435718 = some 9545354 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_5635 : CheckedPrefix 5635 9653210 :=
  extend_prefix prefix_through_5603 (show checkRows [9547218, 9551394, 9554196, 9557364, 9560164, 9565624, 9566904, 9572304, 9574944, 9578684, 9581084, 9585572, 9587300, 9592740, 9595496, 9599240, 9601480, 9605800, 9607672, 9613294, 9615886, 9618886, 9621574, 9626854, 9628438, 9633622, 9635870, 9639622, 9642182, 9647642, 9649514, 9653210] 5603 9545354 = some 9653210 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_5667 : CheckedPrefix 5667 9763348 :=
  extend_prefix prefix_through_5635 (show checkRows [9656026, 9659782, 9662600, 9668238, 9669710, 9675350, 9677510, 9680750, 9683374, 9687886, 9689766, 9695412, 9698228, 9701444, 9703684, 9709334, 9711206, 9716858, 9719418, 9722106, 9724506, 9730162, 9731922, 9737580, 9739836, 9743292, 9745956, 9750804, 9752660, 9756740, 9759572, 9763348] 5635 9653210 = some 9763348 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_5699 : CheckedPrefix 5699 9874860 :=
  extend_prefix prefix_through_5667 (show checkRows [9765940, 9771608, 9772904, 9778416, 9781248, 9784848, 9787684, 9792204, 9793884, 9798744, 9801400, 9805180, 9807420, 9812172, 9814064, 9819746, 9822098, 9825122, 9827964, 9833024, 9834896, 9840584, 9842856, 9846096, 9848940, 9854632, 9856360, 9860584, 9863400, 9867180, 9869340, 9874860] 5667 9763348 = some 9874860 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_5731 : CheckedPrefix 5731 9986120 :=
  extend_prefix prefix_through_5699 (show checkRows [9876300, 9882000, 9884850, 9888650, 9891290, 9895178, 9897074, 9902330, 9905182, 9908622, 9910902, 9916612, 9918148, 9923636, 9926492, 9929516, 9932372, 9938088, 9939992, 9944528, 9946448, 9950260, 9953120, 9958688, 9960560, 9965120, 9967568, 9971176, 9974024, 9979400, 9980920, 9986120] 5699 9874860 = some 9986120 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_5763 : CheckedPrefix 5763 10097116 :=
  extend_prefix prefix_through_5731 (show checkRows [9988984, 9992008, 9994768, 9999088, 10000992, 10006728, 10009428, 10013252, 10015172, 10020912, 10022592, 10028334, 10031198, 10034254, 10036750, 10041670, 10043582, 10049330, 10051530, 10055310, 10058182, 10063402, 10065034, 10069634, 10072510, 10076110, 10078988, 10084292, 10085828, 10090760, 10093532, 10097116] 5731 9986120 = some 10097116 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_5795 : CheckedPrefix 5795 10210308 :=
  extend_prefix prefix_through_5763 (show checkRows [10099716, 10104324, 10106184, 10111800, 10114248, 10118088, 10120392, 10125936, 10127664, 10133164, 10136050, 10138450, 10141186, 10146802, 10148710, 10154488, 10156664, 10160344, 10162780, 10168562, 10170482, 10174706, 10177326, 10181178, 10184070, 10189026, 10190562, 10196352, 10199232, 10203092, 10205988, 10210308] 5763 10097116 = some 10210308 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_5827 : CheckedPrefix 5827 10323706 :=
  extend_prefix prefix_through_5795 (show checkRows [10211892, 10216692, 10219356, 10223220, 10225460, 10231260, 10233192, 10238160, 10241060, 10244084, 10246986, 10252792, 10254552, 10260168, 10262136, 10265688, 10268592, 10274404, 10276132, 10280780, 10283684, 10286996, 10289904, 10294964, 10296500, 10302320, 10305120, 10308996, 10311300, 10315940, 10317880, 10323706] 5795 10210308 = some 10323706 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_5859 : CheckedPrefix 5859 10436542 :=
  extend_prefix prefix_through_5827 (show checkRows [10326466, 10330162, 10332242, 10336946, 10338890, 10344398, 10347314, 10350418, 10353334, 10358710, 10360366, 10366204, 10368508, 10371988, 10374760, 10380602, 10382546, 10386530, 10389338, 10393234, 10395922, 10401770, 10403210, 10409060, 10411220, 10415120, 10418046, 10422726, 10424646, 10430502, 10433302, 10436542] 5827 10323706 = some 10436542 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_5891 : CheckedPrefix 5891 10551172 :=
  extend_prefix prefix_through_5859 (show checkRows [10438878, 10444738, 10446690, 10451490, 10454418, 10457234, 10459742, 10465608, 10467552, 10473420, 10475764, 10479436, 10482364, 10487392, 10489152, 10493752, 10496440, 10500352, 10503290, 10509168, 10510512, 10516392, 10519144, 10522888, 10525828, 10530068, 10532012, 10536884, 10539700, 10543300, 10545460, 10551172] 5859 10436542 = some 10551172 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_5923 : CheckedPrefix 5923 10666592 :=
  extend_prefix prefix_through_5891 (show checkRows [10553132, 10558872, 10561392, 10564512, 10567152, 10573048, 10575012, 10580548, 10582868, 10586228, 10588940, 10594842, 10596762, 10601482, 10604434, 10607994, 10610514, 10616094, 10617662, 10623294, 10626246, 10630134, 10633090, 10636834, 10638626, 10644386, 10647066, 10651010, 10653314, 10659014, 10660670, 10666592] 5891 10551172 = some 10666592 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_5955 : CheckedPrefix 5955 10781044 :=
  extend_prefix prefix_through_5923 (show checkRows [10669552, 10672672, 10675634, 10681560, 10683288, 10687908, 10690276, 10694224, 10697188, 10702756, 10704604, 10709348, 10711844, 10715800, 10718768, 10724706, 10726146, 10731618, 10734588, 10737972, 10740940, 10745420, 10747400, 10753016, 10755988, 10759948, 10761868, 10767268, 10769188, 10775140, 10777876, 10781044] 5923 10666592 = some 10781044 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_5987 : CheckedPrefix 5987 10897910 :=
  extend_prefix prefix_through_5955 (show checkRows [10784020, 10788772, 10790752, 10796552, 10798920, 10802892, 10805592, 10811400, 10813080, 10817848, 10820656, 10824112, 10827088, 10832884, 10834468, 10839580, 10842564, 10846164, 10849020, 10853780, 10855748, 10861544, 10864064, 10868048, 10870160, 10876140, 10878132, 10883892, 10886452, 10889044, 10891924, 10897910] 5955 10781044 = some 10897910 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_6019 : CheckedPrefix 6019 11014984 :=
  extend_prefix prefix_through_5987 (show checkRows [10899902, 10905726, 10908118, 10912110, 10914654, 10920174, 10922118, 10926438, 10929434, 10933430, 10936428, 10941564, 10943164, 10948796, 10951796, 10955492, 10958300, 10963100, 10964540, 10970546, 10973546, 10977550, 10979950, 10985960, 10987952, 10993100, 10995980, 10999180, 11002124, 11007584, 11009440, 11014984] 5987 10897910 = some 11014984 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_6051 : CheckedPrefix 6051 11131486 :=
  extend_prefix prefix_through_6019 (show checkRows [11017000, 11020996, 11024006, 11029694, 11031694, 11036494, 11039354, 11042714, 11045434, 11051462, 11053046, 11058878, 11061566, 11065586, 11068166, 11072646, 11074654, 11080690, 11083708, 11087308, 11089708, 11094880, 11096752, 11102794, 11105814, 11108694, 11111716, 11117762, 11119490, 11125254, 11127454, 11131486] 6019 11014984 = some 11131486 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_6083 : CheckedPrefix 6083 11250174 :=
  extend_prefix prefix_through_6051 (show checkRows [11134302, 11140354, 11142370, 11146498, 11149522, 11153554, 11156338, 11162242, 11163842, 11168882, 11171474, 11175338, 11178362, 11183210, 11185226, 11191292, 11194172, 11197436, 11199860, 11205452, 11207212, 11213284, 11216320, 11219560, 11222080, 11227996, 11230020, 11236098, 11238402, 11242454, 11245494, 11250174] 6051 11131486 = some 11250174 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_6115 : CheckedPrefix 6115 11368672 :=
  extend_prefix prefix_through_6083 (show checkRows [11252046, 11256910, 11259758, 11263814, 11266854, 11272942, 11274286, 11280376, 11283420, 11287476, 11290236, 11294812, 11296828, 11301580, 11304628, 11308444, 11310844, 11316944, 11318960, 11324688, 11327280, 11330160, 11333100, 11338980, 11341012, 11346932, 11349140, 11352596, 11355636, 11361748, 11363784, 11368672] 6083 11250174 = some 11368672 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_6147 : CheckedPrefix 6147 11487382 :=
  extend_prefix prefix_through_6115 (show checkRows [11371432, 11375508, 11377884, 11383764, 11385300, 11391420, 11394480, 11398224, 11401284, 11405484, 11407524, 11413084, 11416140, 11420208, 11422656, 11428786, 11430514, 11436646, 11439712, 11442976, 11445760, 11451232, 11453032, 11458288, 11460736, 11464608, 11467560, 11473702, 11475750, 11480662, 11483290, 11487382] 6115 11368672 = some 11487382 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_6179 : CheckedPrefix 6179 11608418 :=
  extend_prefix prefix_through_6147 (show checkRows [11490294, 11495334, 11496934, 11503084, 11506156, 11509660, 11512540, 11517460, 11519404, 11525384, 11528462, 11532566, 11534486, 11540486, 11542358, 11548520, 11551424, 11554688, 11557770, 11563050, 11565098, 11571038, 11573502, 11577022, 11580106, 11586278, 11588042, 11592362, 11595434, 11599354, 11602442, 11608418] 6147 11487382 = some 11608418 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_6211 : CheckedPrefix 6211 11728756 :=
  extend_prefix prefix_through_6179 (show checkRows [11610050, 11615342, 11618142, 11622246, 11625334, 11630278, 11632338, 11638234, 11640538, 11644662, 11647134, 11653134, 11655150, 11660770, 11663686, 11666470, 11669566, 11675762, 11677826, 11684024, 11686424, 11690168, 11692820, 11699022, 11700862, 11705470, 11708438, 11712574, 11715646, 11720962, 11722546, 11728756] 6179 11608418 = some 11728756 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_6243 : CheckedPrefix 6243 11849400 :=
  extend_prefix prefix_through_6211 (show checkRows [11731860, 11735748, 11738604, 11743084, 11744812, 11751028, 11754136, 11758276, 11760756, 11766976, 11768896, 11774188, 11777292, 11780572, 11783392, 11789128, 11791192, 11797420, 11799532, 11803492, 11806372, 11812312, 11814388, 11819092, 11822208, 11825448, 11828566, 11834422, 11835958, 11842120, 11845240, 11849400] 6211 11728756 = some 11849400 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_6275 : CheckedPrefix 6275 11971410 :=
  extend_prefix prefix_through_6243 (show checkRows [11852064, 11857056, 11859132, 11865378, 11868178, 11872342, 11874842, 11879810, 11881890, 11887506, 11890522, 11893834, 11896650, 11902906, 11904682, 11910362, 11912858, 11917030, 11920030, 11926292, 11928308, 11932580, 11935460, 11939636, 11942768, 11949036, 11950476, 11956746, 11959434, 11963274, 11966410, 11971410] 6243 11849400 = some 11971410 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_6307 : CheckedPrefix 6307 12093178 :=
  extend_prefix prefix_through_6275 (show checkRows [11973498, 11979774, 11982798, 11985966, 11988462, 11994162, 11996250, 12002370, 12005510, 12008854, 12011542, 12017828, 12019908, 12025848, 12028152, 12032328, 12034968, 12040008, 12042104, 12047136, 12050280, 12054476, 12057512, 12063810, 12065250, 12071550, 12074542, 12078342, 12081478, 12086086, 12088186, 12093178] 6275 11971410 = some 12093178 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_6339 : CheckedPrefix 6339 12216526 :=
  extend_prefix prefix_through_6307 (show checkRows [12096130, 12100330, 12102850, 12109160, 12111256, 12117404, 12119804, 12123164, 12126320, 12132636, 12134580, 12140740, 12143236, 12146764, 12149788, 12156110, 12158030, 12162430, 12165592, 12169480, 12172168, 12178496, 12180176, 12186008, 12189172, 12193392, 12196558, 12200878, 12202798, 12209134, 12212302, 12216526] 6307 12093178 = some 12216526 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_6371 : CheckedPrefix 6371 12340372 :=
  extend_prefix prefix_through_6339 (show checkRows [12219054, 12225006, 12226806, 12233148, 12236028, 12239340, 12242328, 12248088, 12250112, 12255548, 12258068, 12262100, 12265268, 12271620, 12273732, 12278532, 12281244, 12285132, 12287852, 12294210, 12295874, 12302234, 12305414, 12309014, 12312038, 12316790, 12318910, 12325276, 12328444, 12332284, 12334300, 12340372] 6339 12216526 = some 12340372 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_6403 : CheckedPrefix 6403 12465586 :=
  extend_prefix prefix_through_6371 (show checkRows [12342460, 12348832, 12352018, 12355218, 12358402, 12363862, 12365986, 12372364, 12374604, 12378852, 12382042, 12387922, 12389650, 12394754, 12397814, 12402070, 12405262, 12411650, 12413330, 12418250, 12421194, 12425454, 12428490, 12433602, 12435522, 12441918, 12444654, 12448866, 12451426, 12457618, 12459538, 12465586] 6371 12340372 = some 12465586 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_6435 : CheckedPrefix 6435 12588354 :=
  extend_prefix prefix_through_6403 (show checkRows [12468786, 12471666, 12474868, 12481084, 12483196, 12488572, 12491132, 12495404, 12498140, 12503860, 12505996, 12511124, 12514324, 12518284, 12521492, 12526952, 12528648, 12535068, 12537876, 12542156, 12545036, 12550156, 12551884, 12558310, 12561522, 12565806, 12568374, 12574638, 12576750, 12582258, 12585474, 12588354] 6403 12465586 = some 12588354 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_6467 : CheckedPrefix 6467 12715424 :=
  extend_prefix prefix_through_6435 (show checkRows [12591570, 12597810, 12599826, 12606082, 12608194, 12612226, 12615446, 12621494, 12623630, 12628782, 12631702, 12635374, 12638254, 12644702, 12646382, 12652832, 12656056, 12660340, 12663100, 12668260, 12670404, 12676264, 12679492, 12683796, 12686100, 12691140, 12693288, 12699448, 12702648, 12706088, 12709208, 12715424] 6435 12588354 = some 12715424 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_6499 : CheckedPrefix 6499 12842058 :=
  extend_prefix prefix_through_6467 (show checkRows [12717104, 12723572, 12726156, 12730464, 12733696, 12740168, 12742136, 12746456, 12749692, 12753724, 12756844, 12762244, 12763972, 12770452, 12773224, 12777544, 12780784, 12785968, 12787992, 12793968, 12797208, 12800880, 12803200, 12809690, 12811850, 12818150, 12821190, 12824646, 12827334, 12833670, 12835722, 12842058] 6467 12715424 = some 12842058 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_6531 : CheckedPrefix 6531 12966946 :=
  extend_prefix prefix_through_6499 (show checkRows [12844458, 12848378, 12851628, 12857196, 12859356, 12864556, 12867808, 12872128, 12875380, 12881584, 12883024, 12889136, 12892016, 12896000, 12899256, 12904464, 12906624, 12911916, 12915174, 12919334, 12921926, 12928446, 12930618, 12936538, 12939322, 12942682, 12945682, 12952042, 12954090, 12960618, 12963226, 12966946] 6499 12842058 = some 12966946 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_6563 : CheckedPrefix 6563 13096168 :=
  extend_prefix prefix_through_6531 (show checkRows [12970026, 12976374, 12978354, 12983578, 12986602, 12990958, 12993754, 12999778, 13001506, 13007806, 13011076, 13015432, 13018696, 13022536, 13024716, 13031262, 13034534, 13038710, 13041310, 13047860, 13049588, 13056140, 13059276, 13062444, 13065404, 13071800, 13073984, 13079600, 13082160, 13086534, 13089606, 13096168] 6531 12966946 = some 13096168 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_6595 : CheckedPrefix 6595 13223026 :=
  extend_prefix prefix_through_6563 (show checkRows [13098352, 13103152, 13105924, 13109884, 13113164, 13119732, 13121460, 13128030, 13131150, 13134894, 13137990, 13143230, 13145406, 13151982, 13154622, 13158654, 13160862, 13167442, 13169634, 13175962, 13179250, 13182754, 13185922, 13191562, 13193722, 13199702, 13202334, 13206390, 13209654, 13215882, 13217754, 13223026] 6563 13096168 = some 13223026 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_6627 : CheckedPrefix 6627 13351404 :=
  extend_prefix prefix_through_6595 (show checkRows [13226098, 13230490, 13233788, 13240386, 13241986, 13247266, 13250566, 13254766, 13257790, 13263070, 13265266, 13271872, 13274656, 13279060, 13281700, 13287700, 13289716, 13295924, 13299230, 13302254, 13305558, 13311654, 13313858, 13320476, 13323116, 13327528, 13330048, 13336456, 13338568, 13343768, 13347080, 13351404] 6595 13223026 = some 13351404 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_6659 : CheckedPrefix 6659 13481550 :=
  extend_prefix prefix_through_6627 (show checkRows [13354716, 13360392, 13361928, 13368192, 13371504, 13375464, 13378644, 13383948, 13385820, 13392456, 13395774, 13400198, 13402822, 13409206, 13411366, 13416550, 13419550, 13423086, 13426408, 13432392, 13434600, 13441080, 13443240, 13447668, 13450992, 13457644, 13459860, 13464700, 13467772, 13471564, 13474892, 13481550] 6627 13351404 = some 13481550 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_6691 : CheckedPrefix 6691 13611874 :=
  extend_prefix prefix_through_6659 (show checkRows [13483278, 13489938, 13493268, 13497708, 13500396, 13505436, 13507436, 13513932, 13517264, 13521152, 13523616, 13529328, 13531536, 13538208, 13541428, 13544948, 13548284, 13554344, 13556216, 13562894, 13565550, 13569710, 13572782, 13579262, 13581486, 13586046, 13589388, 13593840, 13596720, 13603408, 13605184, 13611874] 6659 13481550 = some 13611874 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_6723 : CheckedPrefix 6723 13741154 :=
  extend_prefix prefix_through_6691 (show checkRows [13614730, 13618954, 13622300, 13627196, 13629356, 13635836, 13638972, 13642332, 13644972, 13651672, 13653904, 13660606, 13663950, 13667502, 13670370, 13676706, 13678722, 13685430, 13687830, 13692302, 13695654, 13701366, 13703598, 13708590, 13711758, 13716234, 13719592, 13726310, 13727846, 13733366, 13736726, 13741154] 6691 13611874 = some 13741154 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_6755 : CheckedPrefix 6755 13871896 :=
  extend_prefix prefix_through_6723 (show checkRows [13744434, 13749794, 13751882, 13757462, 13760710, 13765194, 13767882, 13774434, 13776354, 13783086, 13785678, 13789262, 13792622, 13799358, 13801602, 13808026, 13810714, 13814530, 13817900, 13824020, 13826260, 13831300, 13834672, 13838800, 13841680, 13848016, 13849816, 13856368, 13859728, 13864228, 13867288, 13871896] 6723 13741154 = some 13871896 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_6787 : CheckedPrefix 6787 14004022 :=
  extend_prefix prefix_through_6755 (show checkRows [13874144, 13880640, 13883880, 13888380, 13890876, 13897636, 13899484, 13906246, 13909414, 13912614, 13915782, 13922382, 13924590, 13930386, 13933090, 13937410, 13940794, 13947034, 13949290, 13954690, 13957330, 13961830, 13965218, 13971996, 13973788, 13980568, 13983958, 13987414, 13990742, 13995846, 13997862, 14004022] 6755 13871896 = some 14004022 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_6819 : CheckedPrefix 6819 14135836 :=
  extend_prefix prefix_through_6787 (show checkRows [14007414, 14011734, 14014038, 14020828, 14023084, 14029876, 14033152, 14036752, 14040148, 14045968, 14048008, 14054272, 14056832, 14061364, 14064568, 14071370, 14073314, 14078754, 14082034, 14086570, 14089738, 14095918, 14097726, 14103522, 14106642, 14111178, 14114584, 14119736, 14121976, 14128376, 14131292, 14135836] 6787 14004022 = some 14135836 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_6851 : CheckedPrefix 6851 14269976 :=
  extend_prefix prefix_through_6819 (show checkRows [14138236, 14144680, 14146948, 14153770, 14157178, 14160058, 14163470, 14170296, 14172568, 14179396, 14182124, 14186084, 14188964, 14195796, 14197908, 14203372, 14206788, 14211156, 14214300, 14220156, 14221884, 14228724, 14231824, 14236384, 14239632, 14244960, 14246904, 14253544, 14256936, 14261496, 14264216, 14269976] 6819 14135836 = some 14269976 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_6883 : CheckedPrefix 6883 14403612 :=
  extend_prefix prefix_through_6851 (show checkRows [14272256, 14277536, 14280792, 14284440, 14287864, 14294720, 14296988, 14303486, 14305838, 14310410, 14313722, 14320584, 14322504, 14327992, 14331424, 14335312, 14338512, 14345380, 14347204, 14354074, 14357506, 14361874, 14364814, 14369814, 14372094, 14378166, 14381406, 14385990, 14388678, 14394570, 14396730, 14403612] 6851 14269976 = some 14403612 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_6915 : CheckedPrefix 6915 14537352 :=
  extend_prefix prefix_through_6883 (show checkRows [14407052, 14410508, 14413628, 14420348, 14422268, 14429074, 14431570, 14436162, 14439606, 14446326, 14448618, 14453322, 14456762, 14460722, 14464170, 14471068, 14472828, 14479560, 14482248, 14486424, 14489872, 14495392, 14497692, 14504598, 14507718, 14511582, 14514342, 14521252, 14523556, 14530216, 14533672, 14537352] 6883 14403612 = some 14537352 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_6947 : CheckedPrefix 6947 14672678 :=
  extend_prefix prefix_through_6915 (show checkRows [14539944, 14546860, 14549164, 14554924, 14557676, 14562284, 14565744, 14571288, 14573592, 14579112, 14582574, 14587190, 14590646, 14596886, 14598326, 14604990, 14608454, 14613074, 14616540, 14621724, 14623900, 14629840, 14633308, 14637916, 14640684, 14646984, 14649096, 14655856, 14658736, 14662432, 14665732, 14672678] 6915 14537352 = some 14672678 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_6979 : CheckedPrefix 6979 14808374 :=
  extend_prefix prefix_through_6947 (show checkRows [14674982, 14681930, 14684690, 14688650, 14691770, 14698298, 14700458, 14705546, 14708858, 14713490, 14716430, 14723388, 14725180, 14732140, 14735562, 14739762, 14743242, 14747994, 14750262, 14757228, 14760396, 14764796, 14767356, 14774326, 14776294, 14782882, 14786042, 14789642, 14793098, 14800074, 14802398, 14808374] 6947 14672678 = some 14808374 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_7011 : CheckedPrefix 7011 14942902 :=
  extend_prefix prefix_through_6979 (show checkRows [14811158, 14815430, 14818920, 14825902, 14828206, 14833246, 14836234, 14840586, 14844078, 14850798, 14852654, 14859644, 14862812, 14866700, 14869916, 14875508, 14877588, 14884584, 14888082, 14892746, 14895146, 14902146, 14904474, 14911282, 14914546, 14918274, 14921634, 14926674, 14928978, 14935782, 14938582, 14942902] 6979 14808374 = some 14942902 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_7043 : CheckedPrefix 7043 15081832 :=
  extend_prefix prefix_through_7011 (show checkRows [14946406, 14953418, 14955410, 14960690, 14964194, 14968870, 14971950, 14978968, 14980696, 14986264, 14989774, 14994454, 14997958, 15003558, 15005898, 15012924, 15015924, 15020124, 15022716, 15029580, 15031916, 15038396, 15041912, 15045080, 15048596, 15055376, 15057488, 15064526, 15067086, 15071778, 15074790, 15081832] 7011 14942902 = some 15081832 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_7075 : CheckedPrefix 7075 15217886 :=
  extend_prefix prefix_through_7043 (show checkRows [15084176, 15089808, 15093048, 15097584, 15101104, 15106720, 15108560, 15114960, 15118320, 15123020, 15126546, 15131794, 15133810, 15140866, 15144394, 15148714, 15151530, 15158262, 15160382, 15166430, 15169958, 15173702, 15177234, 15184074, 15186234, 15193302, 15195702, 15200414, 15203486, 15209906, 15212246, 15217886] 7043 15081832 = some 15217886 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_7107 : CheckedPrefix 7107 15354374 :=
  extend_prefix prefix_through_7075 (show checkRows [15221246, 15225278, 15228816, 15235894, 15237750, 15244662, 15248202, 15252918, 15255558, 15260742, 15263102, 15269798, 15273334, 15277750, 15280582, 15286654, 15289006, 15295886, 15299432, 15302792, 15306336, 15313236, 15315108, 15321948, 15324748, 15329464, 15332896, 15339998, 15342302, 15347006, 15349886, 15354374] 7075 15217886 = some 15354374 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_7139 : CheckedPrefix 7139 15494910 :=
  extend_prefix prefix_through_7107 (show checkRows [15357926, 15365034, 15366906, 15373458, 15376482, 15381222, 15384778, 15390466, 15392834, 15399294, 15402852, 15406884, 15409700, 15416820, 15419192, 15425880, 15429144, 15432744, 15435792, 15442918, 15445078, 15452206, 15454846, 15459598, 15463162, 15469270, 15471510, 15477214, 15480766, 15485086, 15488530, 15494910] 7107 15354374 = some 15494910 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_7171 : CheckedPrefix 7171 15634398 :=
  extend_prefix prefix_through_7139 (show checkRows [15496446, 15503358, 15506928, 15511688, 15515000, 15520712, 15523088, 15529208, 15532780, 15537544, 15539944, 15547094, 15549462, 15556282, 15559306, 15563050, 15566626, 15573346, 15575730, 15582888, 15585736, 15589336, 15592916, 15598964, 15601340, 15607068, 15610650, 15615426, 15618498, 15625494, 15627398, 15634398] 7139 15494910 = some 15634398 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_7203 : CheckedPrefix 7203 15772712 :=
  extend_prefix prefix_through_7171 (show checkRows [15637638, 15642414, 15645774, 15650574, 15652686, 15659862, 15663318, 15668102, 15670966, 15677938, 15679882, 15686402, 15689986, 15693810, 15697402, 15704588, 15706980, 15712596, 15715468, 15719884, 15723244, 15730436, 15732596, 15738348, 15741420, 15746216, 15749696, 15756560, 15758480, 15765284, 15768596, 15772712] 7171 15634398 = some 15772712 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_7235 : CheckedPrefix 7235 15914092 :=
  extend_prefix prefix_through_7203 (show checkRows [15776312, 15781512, 15783912, 15791118, 15794446, 15799198, 15801646, 15808856, 15811256, 15818468, 15822074, 15825530, 15828730, 15834910, 15837310, 15844528, 15847264, 15851856, 15855288, 15862248, 15864264, 15869704, 15873316, 15877636, 15880948, 15888176, 15890096, 15896288, 15899872, 15904692, 15908308, 15914092] 7203 15772712 = some 15914092 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_7267 : CheckedPrefix 7267 16055308 :=
  extend_prefix prefix_through_7235 (show checkRows [15916468, 15923704, 15926464, 15931000, 15933880, 15940552, 15942792, 15950034, 15953654, 15956822, 15960444, 15967690, 15970090, 15976670, 15979470, 15984302, 15987326, 15994578, 15996738, 16002538, 16006162, 16010802, 16014222, 16019982, 16021742, 16028814, 16032444, 16037268, 16040884, 16046692, 16048756, 16055308] 7235 15914092 = some 16055308 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_7299 : CheckedPrefix 7299 16196364 :=
  extend_prefix prefix_through_7267 (show checkRows [16058740, 16063584, 16066488, 16073088, 16075488, 16081716, 16085352, 16089192, 16092584, 16099460, 16101884, 16108884, 16111188, 16116036, 16119336, 16126618, 16129042, 16134562, 16138204, 16142356, 16145996, 16153052, 16154996, 16161948, 16165592, 16169432, 16172552, 16178384, 16180688, 16187984, 16191504, 16196364] 7267 16055308 = some 16196364 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_7331 : CheckedPrefix 7331 16339750 :=
  extend_prefix prefix_through_7299 (show checkRows [16199244, 16205460, 16207892, 16215020, 16218300, 16222188, 16225548, 16232854, 16234870, 16242178, 16244866, 16249738, 16253386, 16260526, 16262814, 16267134, 16270614, 16275474, 16279132, 16285876, 16287796, 16295116, 16298248, 16303128, 16306788, 16312628, 16314788, 16321668, 16325316, 16329492, 16332420, 16339750] 7299 16196364 = some 16339750 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_7363 : CheckedPrefix 7363 16482626 :=
  extend_prefix prefix_through_7331 (show checkRows [16341958, 16349290, 16352746, 16356634, 16359754, 16365914, 16368358, 16375478, 16378406, 16383298, 16386968, 16393256, 16395560, 16400936, 16404608, 16409288, 16412608, 16419956, 16421636, 16428986, 16432658, 16437194, 16440870, 16446750, 16449198, 16455498, 16458882, 16463322, 16466138, 16473050, 16475498, 16482626] 7331 16339750 = some 16482626 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_7395 : CheckedPrefix 7395 16624392 :=
  extend_prefix prefix_through_7363 (show checkRows [16485770, 16489690, 16493218, 16500394, 16502842, 16510210, 16512850, 16516738, 16520194, 16527394, 16529850, 16535650, 16539330, 16544246, 16547126, 16554302, 16556222, 16562822, 16566512, 16571176, 16574536, 16579576, 16582036, 16589252, 16592944, 16597864, 16600816, 16607800, 16609720, 16617112, 16620808, 16624392] 7363 16482626 = some 16624392 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_7427 : CheckedPrefix 7427 16769750 :=
  extend_prefix prefix_through_7395 (show checkRows [16628004, 16634820, 16637268, 16643568, 16646448, 16651380, 16655080, 16661800, 16664264, 16670184, 16673220, 16678152, 16681848, 16688988, 16690716, 16698126, 16701582, 16705806, 16709166, 16715094, 16717542, 16724958, 16728666, 16733610, 16736106, 16743306, 16745778, 16752618, 16756202, 16759802, 16763390, 16769750] 7395 16624392 = some 16769750 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_7459 : CheckedPrefix 7459 16915602 :=
  extend_prefix prefix_through_7427 (show checkRows [16772222, 16778558, 16781526, 16786478, 16790190, 16797622, 16799710, 16805654, 16808774, 16813526, 16817244, 16824468, 16826388, 16832760, 16836420, 16841376, 16845096, 16851048, 16853352, 16860112, 16863136, 16867696, 16870656, 16878106, 16880482, 16887650, 16891376, 16894736, 16898448, 16905904, 16908144, 16915602] 7427 16769750 = some 16915602 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_7491 : CheckedPrefix 7491 17059034 :=
  extend_prefix prefix_through_7459 (show checkRows [16918578, 16923546, 16926426, 16933434, 16935914, 16941882, 16945614, 16950294, 16954026, 16959786, 16961754, 16968954, 16972682, 16977466, 16981066, 16986346, 16988458, 16995934, 16999672, 17004640, 17007200, 17014680, 17017032, 17023440, 17027180, 17031164, 17034692, 17042178, 17044482, 17051970, 17054514, 17059034] 7459 16915602 = some 17059034 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_7523 : CheckedPrefix 7523 17207296 :=
  extend_prefix prefix_through_7491 (show checkRows [17062778, 17070086, 17072582, 17078574, 17082318, 17086350, 17089914, 17097412, 17099412, 17106324, 17109624, 17114424, 17117592, 17123208, 17125692, 17133198, 17136950, 17141954, 17144954, 17151002, 17153498, 17160318, 17163582, 17167566, 17171322, 17178838, 17180974, 17188318, 17191262, 17196014, 17199774, 17207296] 7491 17059034 = some 17207296 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_7555 : CheckedPrefix 7555 17352420 :=
  extend_prefix prefix_through_7523 (show checkRows [17209456, 17214496, 17218136, 17222744, 17226504, 17234032, 17236032, 17243104, 17246320, 17251180, 17254946, 17260386, 17262882, 17270418, 17274186, 17278482, 17281170, 17288710, 17291218, 17298346, 17301866, 17305882, 17308822, 17316368, 17318672, 17326220, 17329220, 17334248, 17337960, 17343864, 17346380, 17352420] 7523 17207296 = some 17352420 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_7587 : CheckedPrefix 7587 17499042 :=
  extend_prefix prefix_through_7555 (show checkRows [17356196, 17360756, 17364534, 17372092, 17373820, 17381380, 17384944, 17389984, 17393584, 17399216, 17401520, 17407592, 17410952, 17415824, 17418848, 17426240, 17428760, 17436332, 17439572, 17443572, 17447356, 17454932, 17457452, 17463692, 17466716, 17470820, 17474372, 17481954, 17484450, 17490210, 17494002, 17499042] 7555 17352420 = some 17499042 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_7619 : CheckedPrefix 7619 17648462 :=
  extend_prefix prefix_through_7587 (show checkRows [17502282, 17509870, 17511630, 17519220, 17522676, 17527736, 17531532, 17536572, 17539092, 17546512, 17550152, 17554888, 17557768, 17564668, 17566828, 17574430, 17578230, 17581974, 17585776, 17593382, 17595910, 17602426, 17605466, 17610338, 17613778, 17621038, 17623522, 17629610, 17632682, 17637758, 17641262, 17648462] 7587 17499042 = some 17648462 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_7651 : CheckedPrefix 7651 17797104 :=
  extend_prefix prefix_through_7619 (show checkRows [17650478, 17658098, 17661770, 17665730, 17669538, 17675538, 17677938, 17685274, 17689086, 17694170, 17696762, 17703794, 17706290, 17713458, 17716918, 17720982, 17724590, 17731130, 17733506, 17741144, 17744184, 17749260, 17753080, 17760722, 17762738, 17768258, 17772080, 17777176, 17780984, 17788632, 17790552, 17797104] 7619 17648462 = some 17797104 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_7683 : CheckedPrefix 7683 17945200 :=
  extend_prefix prefix_through_7651 (show checkRows [17800928, 17806028, 17809724, 17815844, 17818084, 17824564, 17827840, 17832592, 17835648, 17843100, 17845652, 17853140, 17856964, 17860420, 17864252, 17870652, 17873172, 17880840, 17883624, 17888736, 17892000, 17899672, 17902228, 17908348, 17911948, 17917060, 17920540, 17927116, 17929164, 17936844, 17940496, 17945200] 7651 17797104 = some 17945200 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_7715 : CheckedPrefix 7715 18094964 :=
  extend_prefix prefix_through_7683 (show checkRows [17948784, 17954608, 17956768, 17964454, 17968174, 17972814, 17975886, 17983576, 17986136, 17992688, 17996534, 18000422, 18003878, 18011354, 18013918, 18021616, 18024016, 18028816, 18032666, 18040368, 18042912, 18048720, 18052572, 18056964, 18060644, 18067748, 18069796, 18076796, 18080636, 18085772, 18088796, 18094964] 7683 17945200 = some 18094964 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_7747 : CheckedPrefix 7747 18246430 :=
  extend_prefix prefix_through_7715 (show checkRows [18097532, 18105248, 18108864, 18113784, 18116856, 18123468, 18125628, 18133350, 18137210, 18141290, 18145152, 18152878, 18154990, 18162530, 18165618, 18170766, 18174630, 18181110, 18183686, 18188294, 18192158, 18197314, 18201058, 18208618, 18210634, 18218374, 18221650, 18226578, 18230098, 18236290, 18238870, 18246430] 7715 18094964 = some 18246430 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_7779 : CheckedPrefix 7779 18395968 :=
  extend_prefix prefix_through_7747 (show checkRows [18249982, 18254302, 18257302, 18264694, 18266998, 18274750, 18278626, 18282306, 18285618, 18293374, 18295954, 18303712, 18306784, 18311536, 18315416, 18322064, 18324648, 18330856, 18334376, 18339548, 18343428, 18350724, 18352452, 18359796, 18363492, 18368672, 18372104, 18378304, 18380896, 18386896, 18390784, 18395968] 7747 18246430 = some 18395968 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_7811 : CheckedPrefix 7811 18548736 :=
  extend_prefix prefix_through_7779 (show checkRows [18399072, 18406572, 18409164, 18416724, 18420036, 18424164, 18427812, 18434988, 18437308, 18445096, 18447976, 18452344, 18456232, 18464024, 18466616, 18472848, 18476744, 18481672, 18485008, 18492088, 18494008, 18501512, 18505284, 18510180, 18514080, 18519408, 18522008, 18529568, 18533408, 18538304, 18541104, 18548736] 7779 18395968 = some 18548736 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_7843 : CheckedPrefix 7843 18701140 :=
  extend_prefix prefix_through_7811 (show checkRows [18550896, 18558096, 18562002, 18566162, 18570066, 18577882, 18580486, 18587182, 18589998, 18594678, 18598588, 18606410, 18609002, 18615242, 18618266, 18623482, 18627154, 18634982, 18636998, 18644598, 18648118, 18652582, 18656498, 18662762, 18665370, 18672730, 18676648, 18681400, 18684088, 18691928, 18694540, 18701140] 7811 18548736 = some 18701140 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_7875 : CheckedPrefix 7875 18852250 :=
  extend_prefix prefix_through_7843 (show checkRows [18704884, 18709060, 18712982, 18719246, 18721838, 18729474, 18732594, 18737826, 18741426, 18749278, 18751198, 18757478, 18761398, 18766582, 18770510, 18778070, 18780150, 18786882, 18790812, 18796052, 18799980, 18805260, 18807636, 18815502, 18818862, 18823902, 18827046, 18834438, 18836998, 18844870, 18848650, 18852250] 7843 18701140 = some 18852250 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_7907 : CheckedPrefix 7907 19007664 :=
  extend_prefix prefix_through_7875 (show checkRows [18855810, 18863686, 18866086, 18873964, 18877100, 18882140, 18885512, 18893394, 18895986, 18901890, 18905832, 18910592, 18914176, 18920644, 18922740, 18930012, 18933956, 18939212, 18943158, 18949470, 18951678, 18959374, 18962954, 18968218, 18971338, 18979238, 18981866, 18988634, 18992090, 18995930, 18999758, 19007664] 7875 18852250 = some 19007664 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_7939 : CheckedPrefix 7939 19162510 :=
  extend_prefix prefix_through_7907 (show checkRows [19010296, 19017476, 19020164, 19025420, 19029116, 19036796, 19039432, 19045760, 19049716, 19053748, 19057564, 19065482, 19067402, 19075234, 19078946, 19083914, 19087298, 19093618, 19096258, 19104184, 19108144, 19113424, 19116304, 19122424, 19125064, 19132996, 19136962, 19141010, 19144850, 19152786, 19155054, 19162510] 7907 19007664 = some 19162510 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_7971 : CheckedPrefix 7971 19315762 :=
  extend_prefix prefix_through_7939 (show checkRows [19165678, 19170970, 19174390, 19181566, 19184206, 19189630, 19193438, 19198730, 19202702, 19210650, 19212730, 19220680, 19224040, 19228840, 19232680, 19238728, 19241032, 19248808, 19252592, 19257128, 19260296, 19267820, 19270472, 19278434, 19282034, 19286210, 19289618, 19297298, 19299922, 19307266, 19310450, 19315762] 7939 19162510 = some 19315762 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_8003 : CheckedPrefix 8003 19472118 :=
  extend_prefix prefix_through_7971 (show checkRows [19319746, 19326082, 19328734, 19334334, 19338318, 19343634, 19347622, 19355422, 19357150, 19364762, 19368434, 19373750, 19377734, 19384118, 19386538, 19393342, 19397334, 19402658, 19405602, 19413402, 19415994, 19423986, 19427406, 19431246, 19435242, 19442502, 19445022, 19452582, 19455782, 19460318, 19464318, 19472118] 7971 19315762 = some 19472118 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_8035 : CheckedPrefix 8035 19627428 :=
  extend_prefix prefix_through_8003 (show checkRows [19474582, 19480982, 19484984, 19489976, 19492856, 19500864, 19502976, 19510986, 19514990, 19520330, 19524336, 19529808, 19532464, 19540480, 19544260, 19549120, 19552320, 19559712, 19561992, 19569832, 19573544, 19577784, 19581796, 19589452, 19592116, 19598596, 19601476, 19606828, 19610828, 19618556, 19621004, 19627428] 8003 19472118 = some 19627428 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_8067 : CheckedPrefix 8067 19783072 :=
  extend_prefix prefix_through_8035 (show checkRows [19630788, 19635756, 19639774, 19647812, 19649924, 19656644, 19660664, 19665248, 19669268, 19675700, 19678364, 19685780, 19689796, 19695160, 19697800, 19705672, 19708072, 19716124, 19720150, 19724422, 19728166, 19735066, 19737562, 19745620, 19748500, 19753872, 19757736, 19765056, 19767360, 19773808, 19777696, 19783072] 8035 19627428 = some 19783072 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_8099 : CheckedPrefix 8099 19941382 :=
  extend_prefix prefix_through_8067 (show checkRows [19787104, 19795172, 19797316, 19804228, 19808260, 19813012, 19816672, 19822432, 19825120, 19832960, 19836416, 19841800, 19845000, 19853080, 19855768, 19863656, 19867520, 19870880, 19874600, 19882686, 19885374, 19893462, 19896694, 19901734, 19904998, 19913090, 19915610, 19922082, 19925602, 19930998, 19935046, 19941382] 8067 19783072 = some 19941382 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_8131 : CheckedPrefix 8131 20099684 :=
  extend_prefix prefix_through_8099 (show checkRows [19943542, 19951642, 19955692, 19960876, 19964924, 19971404, 19973708, 19980968, 19985020, 19990012, 19993252, 20001362, 20003858, 20010338, 20014394, 20018714, 20022770, 20030886, 20033286, 20041030, 20043718, 20049130, 20053030, 20061152, 20063856, 20069856, 20073664, 20078200, 20082232, 20089612, 20091772, 20099684] 8099 19941382 = some 20099684 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_8163 : CheckedPrefix 8163 20257512 :=
  extend_prefix prefix_through_8131 (show checkRows [20103500, 20108920, 20112364, 20118868, 20121556, 20129512, 20133256, 20138680, 20141560, 20148532, 20151084, 20158732, 20162796, 20167116, 20171188, 20179334, 20181638, 20189478, 20192718, 20197038, 20201110, 20208970, 20211670, 20217238, 20221314, 20226750, 20230828, 20238748, 20240796, 20248956, 20252076, 20257512] 8131 20099684 = some 20257512 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_8195 : CheckedPrefix 8195 20416830 :=
  extend_prefix prefix_through_8163 (show checkRows [20261256, 20267416, 20270136, 20278302, 20282382, 20287038, 20290062, 20298232, 20300944, 20308364, 20312324, 20316644, 20320100, 20327012, 20329588, 20337766, 20341030, 20346430, 20350520, 20357492, 20359892, 20366436, 20370528, 20375984, 20379856, 20387596, 20389324, 20397514, 20401610, 20407070, 20410910, 20416830] 8163 20257512 = some 20416830 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_8227 : CheckedPrefix 8227 20576924 :=
  extend_prefix prefix_through_8195 (show checkRows [20419558, 20426578, 20430676, 20436136, 20439336, 20447340, 20450072, 20457632, 20461136, 20465504, 20469224, 20477120, 20479712, 20487920, 20491200, 20495424, 20499528, 20507508, 20510172, 20516412, 20520156, 20525076, 20528592, 20536810, 20538986, 20547206, 20551316, 20556796, 20560892, 20566412, 20569148, 20576924] 8195 20416830 = some 20576924 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_8259 : CheckedPrefix 8259 20736626 :=
  extend_prefix prefix_through_8227 (show checkRows [20580444, 20585484, 20588772, 20597002, 20599354, 20607586, 20611502, 20615822, 20619742, 20627978, 20630722, 20637082, 20640346, 20645626, 20649418, 20657660, 20660396, 20666540, 20669780, 20675276, 20679396, 20687460, 20689460, 20697452, 20701576, 20706256, 20710382, 20716430, 20719118, 20726994, 20731122, 20736626] 8227 20576924 = some 20736626 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_8291 : CheckedPrefix 8291 20898734 :=
  extend_prefix prefix_through_8259 (show checkRows [20739410, 20746910, 20749502, 20757764, 20761892, 20765924, 20770056, 20777136, 20779632, 20787900, 20791204, 20796712, 20800392, 20808664, 20811016, 20817616, 20821752, 20827032, 20831170, 20838946, 20841058, 20847610, 20851610, 20856610, 20860498, 20867122, 20869882, 20878168, 20881624, 20887132, 20890444, 20898734] 8259 20736626 = some 20898734 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_8323 : CheckedPrefix 8323 21059882 :=
  extend_prefix prefix_through_8291 (show checkRows [20901494, 20909786, 20913146, 20916890, 20920730, 20929026, 20931786, 20939850, 20943130, 20948662, 20952214, 20959738, 20962490, 20968490, 20972642, 20977682, 20981642, 20988758, 20990966, 20999276, 21003428, 21008612, 21012768, 21019416, 21021576, 21029892, 21034050, 21039386, 21042458, 21050570, 21053162, 21059882] 8291 20898734 = some 21059882 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_8355 : CheckedPrefix 8355 21220618 :=
  extend_prefix prefix_through_8323 (show checkRows [21064042, 21068362, 21072322, 21079882, 21082650, 21090978, 21093666, 21099218, 21103382, 21111062, 21113834, 21120498, 21124658, 21129410, 21133190, 21141230, 21143438, 21151322, 21155354, 21160862, 21164414, 21171086, 21173630, 21181470, 21185642, 21190482, 21193802, 21200954, 21203642, 21211994, 21216170, 21220618] 8323 21059882 = some 21220618 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_8387 : CheckedPrefix 8387 21385082 :=
  extend_prefix prefix_through_8355 (show checkRows [21224794, 21232954, 21235330, 21243034, 21245914, 21251482, 21255514, 21263876, 21266436, 21272148, 21276196, 21281772, 21285948, 21294316, 21296476, 21304076, 21307244, 21312824, 21316880, 21323480, 21326264, 21334640, 21338700, 21343236, 21346580, 21354196, 21356716, 21364916, 21369076, 21373108, 21376696, 21385082] 8355 21220618 = some 21385082 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_8419 : CheckedPrefix 8419 21548984 :=
  extend_prefix prefix_through_8387 (show checkRows [21387866, 21396254, 21399606, 21405198, 21409390, 21415870, 21418666, 21425002, 21429198, 21434778, 21438234, 21446370, 21448290, 21456390, 21460590, 21466190, 21469990, 21476550, 21479346, 21486546, 21490746, 21496350, 21499598, 21507350, 21510150, 21518338, 21521938, 21525778, 21529970, 21537926, 21540566, 21548984] 8387 21385082 = some 21548984 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_8451 : CheckedPrefix 8451 21711112 :=
  extend_prefix prefix_through_8419 (show checkRows [21552344, 21557144, 21561354, 21569776, 21572368, 21579088, 21582908, 21588420, 21591948, 21600376, 21602616, 21611046, 21614886, 21620502, 21624718, 21630478, 21633070, 21640030, 21644248, 21649624, 21652984, 21661036, 21663412, 21671854, 21676074, 21680570, 21684650, 21693096, 21695656, 21702376, 21705496, 21711112] 8419 21548984 = some 21711112 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_8483 : CheckedPrefix 8483 21877924 :=
  extend_prefix prefix_through_8451 (show checkRows [21715336, 21723604, 21726420, 21732756, 21736356, 21741992, 21746220, 21753900, 21756108, 21764568, 21768798, 21773118, 21777166, 21783934, 21786558, 21795024, 21799056, 21804696, 21807336, 21815568, 21818384, 21826592, 21830588, 21835068, 21838956, 21846180, 21848988, 21857268, 21860596, 21865716, 21869956, 21877924] 8451 21711112 = some 21877924 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_8515 : CheckedPrefix 8515 22041918 :=
  extend_prefix prefix_through_8483 (show checkRows [21880324, 21887108, 21891350, 21896630, 21900870, 21908694, 21910950, 21918222, 21922062, 21927390, 21931470, 21938262, 21941046, 21949222, 21952858, 21958522, 21961722, 21970222, 21972814, 21980534, 21984782, 21988670, 21992922, 22001202, 22004034, 22012350, 22015518, 22021190, 22024646, 22033158, 22035678, 22041918] 8483 21877924 = some 22041918 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_8547 : CheckedPrefix 8547 22206960 :=
  extend_prefix prefix_through_8515 (show checkRows [22046174, 22051486, 22055744, 22063040, 22065280, 22073800, 22078060, 22083736, 22087996, 22093996, 22096348, 22104874, 22108714, 22114398, 22117806, 22125870, 22128678, 22135542, 22139542, 22144086, 22147926, 22156462, 22159306, 22167844, 22170724, 22175908, 22180178, 22188720, 22191536, 22198368, 22202640, 22206960] 8515 22041918 = some 22206960 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_8579 : CheckedPrefix 8579 22375888 :=
  extend_prefix prefix_through_8547 (show checkRows [22211232, 22219596, 22221756, 22229788, 22234060, 22239760, 22243072, 22249568, 22252208, 22260524, 22264404, 22270092, 22273484, 22280816, 22283668, 22292230, 22296510, 22301070, 22305352, 22313248, 22315552, 22322752, 22326176, 22331888, 22336172, 22344744, 22347600, 22353480, 22357704, 22363416, 22367704, 22375888] 8547 22206960 = some 22375888 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_8611 : CheckedPrefix 8611 22542818 :=
  extend_prefix prefix_through_8579 (show checkRows [22377808, 22386388, 22390060, 22395780, 22399812, 22406212, 22409020, 22417300, 22421332, 22426228, 22429660, 22437360, 22440208, 22448128, 22452424, 22456984, 22460656, 22469252, 22472116, 22480714, 22484074, 22489594, 22493114, 22500482, 22503338, 22510218, 22514178, 22519578, 22523866, 22532474, 22534394, 22542818] 8579 22375888 = some 22542818 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_8643 : CheckedPrefix 8643 22710222 :=
  extend_prefix prefix_through_8611 (show checkRows [22547122, 22552162, 22556338, 22563226, 22566090, 22573470, 22577610, 22582602, 22586042, 22594394, 22597262, 22605884, 22609244, 22613644, 22617712, 22626338, 22629210, 22637838, 22641286, 22646182, 22650118, 22658566, 22661442, 22667682, 22671714, 22677470, 22681166, 22689590, 22691894, 22700534, 22704678, 22710222] 8611 22542818 = some 22710222 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_8675 : CheckedPrefix 8675 22877928 :=
  extend_prefix prefix_through_8643 (show checkRows [22714542, 22719726, 22722326, 22730972, 22735020, 22740600, 22744040, 22752440, 22754888, 22763016, 22767342, 22771950, 22776270, 22784130, 22786722, 22794138, 22797594, 22803366, 22807566, 22816228, 22818964, 22825892, 22829600, 22835324, 22839244, 22847912, 22850088, 22857480, 22861800, 22866672, 22871008, 22877928] 8643 22710222 = some 22877928 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_8707 : CheckedPrefix 8707 23047998 :=
  extend_prefix prefix_through_8675 (show checkRows [22880808, 22889484, 22893822, 22899062, 22901942, 22910622, 22913514, 22921722, 22925706, 22930314, 22934514, 22941426, 22944306, 22952994, 22956114, 22961906, 22966066, 22974758, 22977134, 22983758, 22988102, 22993430, 22997778, 23006476, 23008716, 23015436, 23019540, 23025336, 23029432, 23036392, 23039292, 23047998] 8675 22877928 = some 23047998 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_8739 : CheckedPrefix 8739 23216732 :=
  extend_prefix prefix_through_8707 (show checkRows [23051718, 23057522, 23060690, 23069090, 23071730, 23080442, 23084798, 23088734, 23093090, 23101406, 23104310, 23113028, 23116484, 23121668, 23125364, 23132564, 23135468, 23142428, 23146790, 23152606, 23156966, 23164022, 23166326, 23175056, 23179232, 23184832, 23188792, 23195776, 23198080, 23206816, 23210912, 23216732] 8707 23047998 = some 23216732 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_8771 : CheckedPrefix 8771 23387534 :=
  extend_prefix prefix_through_8739 (show checkRows [23219900, 23228640, 23231400, 23238888, 23243256, 23247416, 23251788, 23260534, 23263450, 23271514, 23274514, 23280346, 23284714, 23293466, 23296382, 23302910, 23306870, 23311838, 23316038, 23324318, 23326622, 23335382, 23339414, 23344958, 23348702, 23355710, 23358626, 23366586, 23370938, 23376554, 23380058, 23387534] 8739 23216732 = some 23387534 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_8803 : CheckedPrefix 8803 23559250 :=
  extend_prefix prefix_through_8771 (show checkRows [23390222, 23398682, 23402922, 23407242, 23411626, 23420206, 23422366, 23431144, 23434648, 23440500, 23444890, 23453672, 23456552, 23462552, 23466732, 23472332, 23476388, 23483748, 23486084, 23494668, 23498412, 23504268, 23508664, 23515696, 23518624, 23526940, 23531204, 23536220, 23539420, 23547532, 23550448, 23559250] 8771 23387534 = some 23559250 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_8835 : CheckedPrefix 8835 23728104 :=
  extend_prefix prefix_through_8803 (show checkRows [23563450, 23568138, 23571594, 23580400, 23583328, 23591732, 23595252, 23600532, 23604936, 23612484, 23615172, 23621892, 23625924, 23631800, 23636208, 23645026, 23647042, 23655862, 23659862, 23665366, 23669774, 23676814, 23679754, 23686666, 23691078, 23696910, 23700438, 23709268, 23712084, 23720004, 23723784, 23728104] 8803 23559250 = some 23728104 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_8867 : CheckedPrefix 8867 23903416 :=
  extend_prefix prefix_through_8835 (show checkRows [23732428, 23741264, 23744204, 23753042, 23756114, 23761154, 23765574, 23774142, 23776782, 23783502, 23787924, 23793816, 23797560, 23806408, 23808728, 23817360, 23821784, 23827208, 23831384, 23836664, 23839544, 23847864, 23852148, 23858052, 23861588, 23870448, 23872968, 23881830, 23886246, 23890950, 23894550, 23903416] 8835 23728104 = some 23903416 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_8899 : CheckedPrefix 8899 24075872 :=
  extend_prefix prefix_through_8867 (show checkRows [23906368, 23913928, 23917472, 23923384, 23927816, 23936204, 23938892, 23945892, 23949684, 23955044, 23959268, 23967452, 23969756, 23978448, 23982888, 23987856, 23992296, 23999400, 24002360, 24011246, 24015246, 24021170, 24024194, 24032546, 24035138, 24044030, 24048476, 24053212, 24057628, 24064828, 24067792, 24075872] 8867 23903416 = some 24075872 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_8931 : CheckedPrefix 8931 24247830 :=
  extend_prefix prefix_through_8899 (show checkRows [24079392, 24084936, 24089386, 24097954, 24100450, 24106978, 24111298, 24117234, 24121394, 24130094, 24132254, 24139382, 24143830, 24149770, 24154226, 24161354, 24164322, 24172962, 24176490, 24182430, 24185982, 24194082, 24197054, 24205976, 24210200, 24214040, 24218502, 24227238, 24230118, 24239046, 24242358, 24247830] 8899 24075872 = some 24247830 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_8963 : CheckedPrefix 8963 24423674 :=
  extend_prefix prefix_through_8931 (show checkRows [24251190, 24260122, 24263098, 24270242, 24274706, 24280646, 24284966, 24292622, 24294990, 24303930, 24308122, 24313522, 24317554, 24324706, 24327226, 24335762, 24340234, 24345850, 24349410, 24358360, 24361336, 24369004, 24372964, 24377716, 24382192, 24390304, 24393288, 24401448, 24404520, 24410232, 24414712, 24423674] 8931 24247830 = some 24423674 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_8995 : CheckedPrefix 8995 24595916 :=
  extend_prefix prefix_through_8963 (show checkRows [24426626, 24433106, 24437588, 24442628, 24446804, 24455772, 24457884, 24466854, 24471338, 24477314, 24481154, 24488314, 24490874, 24499614, 24504036, 24509796, 24513380, 24521072, 24524060, 24532340, 24536828, 24541612, 24546104, 24553664, 24556208, 24565008, 24568368, 24574200, 24578680, 24586776, 24589772, 24595916] 8963 24423674 = some 24595916 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_9027 : CheckedPrefix 9027 24771244 :=
  extend_prefix prefix_through_8995 (show checkRows [24600044, 24606040, 24610120, 24619118, 24621518, 24630518, 24634370, 24640370, 24644870, 24652070, 24654878, 24663884, 24668380, 24672700, 24676028, 24685038, 24688038, 24697050, 24701556, 24706356, 24710052, 24718872, 24721860, 24730540, 24733740, 24739500, 24743652, 24751380, 24754324, 24761164, 24765676, 24771244] 8995 24595916 = some 24771244 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_9059 : CheckedPrefix 9059 24950200 :=
  extend_prefix prefix_through_9027 (show checkRows [24775564, 24784592, 24786608, 24794808, 24799320, 24805340, 24809856, 24816480, 24819480, 24827220, 24831738, 24837458, 24841042, 24850082, 24852802, 24861844, 24865300, 24870052, 24874574, 24883430, 24886118, 24895166, 24898766, 24903926, 24908246, 24916466, 24919478, 24926718, 24931230, 24937266, 24941142, 24950200] 9027 24771244 = some 24950200 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_9091 : CheckedPrefix 9091 25125800 :=
  extend_prefix prefix_through_9059 (show checkRows [24952600, 24960280, 24964592, 24970208, 24974288, 24980336, 24983356, 24992422, 24996954, 25002998, 25006622, 25015454, 25018046, 25026866, 25031042, 25035442, 25039978, 25048714, 25051530, 25059306, 25062922, 25068970, 25073254, 25082014, 25085038, 25091902, 25095382, 25100950, 25105430, 25114310, 25116710, 25125800] 9059 24950200 = some 25125800 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_9123 : CheckedPrefix 9123 25301548 :=
  extend_prefix prefix_through_9091 (show checkRows [25130344, 25135528, 25140074, 25146858, 25149882, 25158142, 25162690, 25168738, 25171618, 25180222, 25183102, 25192204, 25196748, 25201596, 25205964, 25213764, 25216404, 25225512, 25229152, 25235224, 25239448, 25247848, 25250368, 25257656, 25262024, 25268096, 25272512, 25280792, 25283096, 25290908, 25295468, 25301548] 9091 25125800 = some 25301548 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_9155 : CheckedPrefix 9155 25479954 :=
  extend_prefix prefix_through_9123 (show checkRows [25306108, 25313308, 25316116, 25325242, 25329130, 25334826, 25338106, 25346818, 25349858, 25358990, 25363556, 25367588, 25372148, 25381284, 25384328, 25392104, 25395752, 25401272, 25405184, 25414064, 25417088, 25424048, 25428336, 25434432, 25439004, 25446840, 25449240, 25458390, 25462230, 25468278, 25472634, 25479954] 9123 25301548 = some 25479954 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_9187 : CheckedPrefix 9187 25659060 :=
  extend_prefix prefix_through_9155 (show checkRows [25482546, 25491702, 25496022, 25501902, 25505550, 25514710, 25517758, 25524478, 25528846, 25533262, 25537844, 25546820, 25549860, 25558804, 25561924, 25568032, 25572616, 25581788, 25584548, 25591868, 25596188, 25600940, 25605164, 25614140, 25616444, 25625624, 25630214, 25636334, 25640174, 25646814, 25649874, 25659060] 9155 25479954 = some 25659060 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_9219 : CheckedPrefix 9219 25836070 :=
  extend_prefix prefix_through_9187 (show checkRows [25663652, 25669772, 25673444, 25680644, 25683700, 25692548, 25697144, 25702040, 25706000, 25714640, 25717232, 25726430, 25729950, 25736082, 25740534, 25749736, 25752520, 25758808, 25763410, 25768810, 25773410, 25782618, 25785066, 25794066, 25797930, 25803834, 25808154, 25815066, 25818138, 25826634, 25830814, 25836070] 9187 25659060 = some 25836070 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_9251 : CheckedPrefix 9251 26017402 :=
  extend_prefix prefix_through_9219 (show checkRows [25839750, 25848970, 25851882, 25860682, 25865290, 25870090, 25874038, 25883264, 25886336, 25894716, 25898076, 25903836, 25908444, 25916352, 25919268, 25926652, 25931268, 25937424, 25941864, 25951102, 25953022, 25962262, 25966882, 25972498, 25977118, 25984342, 25987246, 25995166, 25999518, 26005682, 26009282, 26017402] 9219 25836070 = some 26017402 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_9283 : CheckedPrefix 9283 26198394 :=
  extend_prefix prefix_through_9251 (show checkRows [26020474, 26029222, 26033182, 26038110, 26042334, 26051590, 26054674, 26063690, 26067386, 26072678, 26076878, 26085926, 26088998, 26095910, 26100390, 26106566, 26110526, 26118446, 26120894, 26129966, 26134286, 26139886, 26144522, 26150762, 26153850, 26163126, 26167764, 26173944, 26177528, 26186808, 26189112, 26198394] 9251 26017402 = some 26198394 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_9315 : CheckedPrefix 9315 26377716 :=
  extend_prefix prefix_through_9283 (show checkRows [26202594, 26207538, 26212180, 26221180, 26224204, 26232160, 26235872, 26241704, 26246104, 26255396, 26258492, 26264732, 26268668, 26274860, 26279508, 26288244, 26290644, 26299744, 26304394, 26309698, 26314346, 26321786, 26324546, 26333586, 26337858, 26343794, 26346818, 26356128, 26359200, 26368308, 26372964, 26377716] 9283 26198394 = some 26377716 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_9347 : CheckedPrefix 9347 26560536 :=
  extend_prefix prefix_through_9315 (show checkRows [26382068, 26389328, 26392432, 26401750, 26405462, 26411174, 26415698, 26425020, 26427612, 26435052, 26439714, 26445930, 26450090, 26458910, 26461390, 26468950, 26473614, 26479374, 26483670, 26491134, 26494238, 26503574, 26507270, 26512910, 26516638, 26525978, 26529074, 26538416, 26543024, 26547248, 26551920, 26560536] 9315 26377716 = some 26560536 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_9379 : CheckedPrefix 9379 26743364 :=
  extend_prefix prefix_through_9347 (show checkRows [26563416, 26572764, 26575964, 26582192, 26586176, 26595284, 26598400, 26605880, 26610556, 26616792, 26621470, 26629450, 26631754, 26639674, 26644174, 26650414, 26655094, 26662582, 26665246, 26673310, 26677990, 26684218, 26687962, 26697332, 26700132, 26707476, 26712012, 26717012, 26721684, 26731060, 26734180, 26743364] 9347 26560536 = some 26743364 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_9411 : CheckedPrefix 9411 26924172 :=
  extend_prefix prefix_through_9379 (show checkRows [26746532, 26752564, 26757254, 26765774, 26768590, 26776094, 26780198, 26785526, 26790218, 26799338, 26801834, 26811224, 26815912, 26821912, 26825512, 26833024, 26836048, 26845444, 26849980, 26855740, 26859420, 26866908, 26870040, 26879442, 26884142, 26888462, 26893164, 26902140, 26904828, 26914140, 26917900, 26924172] 9379 26743364 = some 26924172 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_9443 : CheckedPrefix 9443 27109142 :=
  extend_prefix prefix_through_9411 (show checkRows [26928492, 26937904, 26941036, 26947468, 26951708, 26957756, 26962172, 26971590, 26974086, 26983506, 26987538, 26993802, 26998122, 27004842, 27007982, 27016542, 27021254, 27026630, 27030150, 27039580, 27042700, 27052132, 27056708, 27061316, 27065348, 27074784, 27077424, 27086862, 27090574, 27096862, 27101582, 27109142] 9411 26924172 = some 27109142 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_9475 : CheckedPrefix 9475 27292804 :=
  extend_prefix prefix_through_9443 (show checkRows [27112286, 27119838, 27124560, 27130632, 27135352, 27143932, 27146092, 27154804, 27159220, 27165204, 27169740, 27176940, 27180076, 27188140, 27192868, 27199168, 27202528, 27211988, 27214940, 27224402, 27228146, 27233186, 27237918, 27247384, 27250528, 27259424, 27263208, 27268008, 27272616, 27282088, 27285244, 27292804] 9443 27109142 = some 27292804 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_9507 : CheckedPrefix 9507 27475430 :=
  extend_prefix prefix_through_9475 (show checkRows [27297292, 27303124, 27307180, 27316658, 27319154, 27328118, 27332418, 27338466, 27343206, 27349686, 27352566, 27361822, 27366558, 27372882, 27376338, 27385828, 27388516, 27397136, 27401736, 27406776, 27411520, 27421016, 27424180, 27431836, 27435436, 27441768, 27446518, 27454582, 27457462, 27465062, 27469094, 27475430] 9475 27292804 = some 27475430 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_9539 : CheckedPrefix 9539 27663788 :=
  extend_prefix prefix_through_9507 (show checkRows [27480182, 27489398, 27491926, 27501436, 27505916, 27511316, 27515936, 27522816, 27525696, 27534876, 27539634, 27545610, 27548682, 27558202, 27561238, 27570566, 27575326, 27580366, 27584686, 27592846, 27596014, 27604798, 27608606, 27614942, 27619706, 27629238, 27631950, 27639574, 27644310, 27649750, 27654250, 27663788] 9507 27475430 = some 27663788 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_9571 : CheckedPrefix 9571 27848382 :=
  extend_prefix prefix_through_9539 (show checkRows [27666284, 27674012, 27678404, 27684764, 27689532, 27696748, 27699772, 27709318, 27712918, 27719278, 27723078, 27732628, 27735796, 27745076, 27749556, 27753588, 27758364, 27767400, 27770532, 27779112, 27782920, 27789292, 27793384, 27802744, 27805928, 27813576, 27818358, 27824730, 27828954, 27837150, 27839390, 27848382] 9539 27663788 = some 27848382 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_9603 : CheckedPrefix 9603 28034352 :=
  extend_prefix prefix_through_9571 (show checkRows [27853166, 27859546, 27864332, 27871972, 27874564, 27883924, 27888712, 27894832, 27898656, 27906576, 27909768, 27917760, 27922544, 27927584, 27932376, 27941962, 27944906, 27954230, 27957494, 27963566, 27967886, 27977246, 27980126, 27987326, 27992122, 27997594, 28002392, 28011632, 28014192, 28023792, 28028592, 28034352] 9571 27848382 = some 28034352 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_9635 : CheckedPrefix 9635 28221902 :=
  extend_prefix prefix_through_9603 (show checkRows [28038468, 28045636, 28048836, 28057692, 28062492, 28068896, 28072616, 28080848, 28084016, 28093628, 28097588, 28102708, 28107508, 28116904, 28119640, 28129258, 28132714, 28139122, 28143634, 28153256, 28156456, 28162456, 28167268, 28173684, 28178276, 28187904, 28190448, 28200078, 28204110, 28209726, 28214542, 28221902] 9603 28034352 = some 28221902 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_9667 : CheckedPrefix 9667 28409954 :=
  extend_prefix prefix_through_9635 (show checkRows [28224782, 28233978, 28238658, 28243842, 28247682, 28256982, 28260194, 28269836, 28274656, 28279792, 28283536, 28292296, 28295464, 28305112, 28308952, 28315384, 28319920, 28328152, 28331368, 28339088, 28343568, 28349616, 28353996, 28362900, 28365012, 28374672, 28379502, 28385942, 28390742, 28398470, 28401674, 28409954] 9635 28221902 = some 28409954 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_9699 : CheckedPrefix 9699 28597508 :=
  extend_prefix prefix_through_9667 (show checkRows [28414786, 28420626, 28424490, 28433634, 28436514, 28445602, 28449742, 28454782, 28459422, 28469098, 28472322, 28482000, 28485520, 28491040, 28495732, 28504972, 28508188, 28515292, 28519940, 28526396, 28530524, 28540212, 28542516, 28551316, 28556160, 28562604, 28567284, 28573908, 28577108, 28586804, 28591268, 28597508] 9667 28409954 = some 28597508 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_9731 : CheckedPrefix 9731 28786890 :=
  extend_prefix prefix_through_9699 (show checkRows [28601348, 28610852, 28613372, 28622732, 28627580, 28632748, 28637368, 28646488, 28649720, 28657496, 28661376, 28667280, 28672128, 28680948, 28684184, 28691576, 28695728, 28701968, 28706672, 28716390, 28718982, 28728702, 28733562, 28739106, 28742946, 28750706, 28753946, 28763466, 28768074, 28774146, 28777458, 28786890] 9699 28597508 = some 28786890 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_9763 : CheckedPrefix 9763 28977408 :=
  extend_prefix prefix_through_9731 (show checkRows [28790130, 28799862, 28804542, 28809182, 28814046, 28821678, 28824918, 28834656, 28838544, 28844624, 28849494, 28859236, 28861924, 28869716, 28874136, 28880292, 28885164, 28894912, 28897312, 28905628, 28910204, 28916704, 28921580, 28929380, 28932620, 28941480, 28945320, 28951824, 28955664, 28965156, 28968408, 28977408] 9731 28786890 = some 28977408 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_9795 : CheckedPrefix 9795 29165366 :=
  extend_prefix prefix_through_9763 (show checkRows [28982288, 28986608, 28991216, 29000982, 29003862, 29013630, 29017534, 29024046, 29028222, 29037630, 29040870, 29047910, 29052326, 29058842, 29063730, 29071290, 29073882, 29083662, 29088414, 29094930, 29099818, 29107162, 29109946, 29119732, 29124624, 29130624, 29134144, 29143934, 29147006, 29155394, 29160150, 29165366] 9763 28977408 = some 29165366 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_9827 : CheckedPrefix 9827 29357736 :=
  extend_prefix prefix_through_9795 (show checkRows [29170046, 29179646, 29182726, 29192246, 29195606, 29201546, 29205914, 29215716, 29218740, 29226228, 29231130, 29236722, 29241618, 29250834, 29253426, 29263236, 29267676, 29274216, 29278416, 29285616, 29288880, 29298696, 29303604, 29310144, 29314064, 29321984, 29325256, 29333536, 29338432, 29343632, 29348256, 29357736] 9795 29165366 = some 29357736 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_9859 : CheckedPrefix 9859 29550840 :=
  extend_prefix prefix_through_9827 (show checkRows [29360328, 29370156, 29374084, 29380356, 29385268, 29395100, 29398060, 29404780, 29409696, 29416248, 29421166, 29431004, 29433564, 29442636, 29446524, 29452668, 29457332, 29464452, 29467728, 29477304, 29482224, 29487768, 29491688, 29501538, 29504818, 29514446, 29518982, 29524166, 29528006, 29537862, 29540982, 29550840] 9827 29357736 = some 29550840 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_9891 : CheckedPrefix 9891 29739714 :=
  extend_prefix prefix_through_9859 (show checkRows [29554424, 29560616, 29565546, 29573994, 29577258, 29585146, 29590078, 29595358, 29600290, 29609950, 29612158, 29622028, 29626956, 29633532, 29638468, 29646268, 29649556, 29657428, 29661908, 29668244, 29671700, 29681300, 29684540, 29694422, 29698646, 29703910, 29708852, 29718738, 29722002, 29730402, 29734098, 29739714] 9859 29550840 = some 29739714 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_9923 : CheckedPrefix 9923 29934640 :=
  extend_prefix prefix_through_9891 (show checkRows [29744658, 29753778, 29756850, 29764762, 29769706, 29776302, 29780502, 29789862, 29792262, 29802162, 29807112, 29813712, 29818656, 29825424, 29828448, 29838354, 29843306, 29849894, 29853854, 29862174, 29864958, 29874418, 29879374, 29884654, 29889406, 29899066, 29902090, 29909866, 29913706, 29920318, 29924718, 29934640] 9891 29739714 = some 29934640 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_9955 : CheckedPrefix 9955 30127316 :=
  extend_prefix prefix_through_9923 (show checkRows [29937944, 29945864, 29950112, 29956724, 29961332, 29971260, 29973900, 29983830, 29988390, 29993430, 29998396, 30006340, 30009508, 30018904, 30023872, 30030496, 30033856, 30043796, 30047108, 30056828, 30061308, 30065916, 30070888, 30079120, 30082432, 30092380, 30096340, 30102700, 30107660, 30117308, 30120116, 30127316] 9923 29934640 = some 30127316 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_9987 : CheckedPrefix 9987 30320764 :=
  extend_prefix prefix_through_9955 (show checkRows [30131996, 30138632, 30143216, 30152720, 30155344, 30163876, 30168548, 30175028, 30179812, 30187780, 30190780, 30200746, 30204970, 30211614, 30215598, 30224646, 30227958, 30237930, 30242916, 30247236, 30251940, 30261000, 30264324, 30273700, 30277684, 30284332, 30288292, 30298060, 30301132, 30309116, 30314108, 30320764] 9955 30127316 = some 30320764 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_10019 : CheckedPrefix 10019 30516902 :=
  extend_prefix prefix_through_9987 (show checkRows [30325284, 30333840, 30336432, 30346224, 30351216, 30357876, 30362592, 30370584, 30373272, 30382488, 30387486, 30393486, 30397486, 30407278, 30410610, 30419178, 30423978, 30428906, 30433908, 30443914, 30447226, 30457234, 30460114, 30466554, 30471558, 30480198, 30483534, 30491542, 30496534, 30502150, 30507158, 30516902] 9987 30320764 = some 30516902 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_10051 : CheckedPrefix 10051 30711260 :=
  extend_prefix prefix_through_10019 (show checkRows [30519558, 30528658, 30533668, 30539812, 30544084, 30552084, 30555420, 30565140, 30569892, 30576576, 30580288, 30588880, 30591760, 30601588, 30606404, 30611732, 30616340, 30626376, 30629232, 30639270, 30643270, 30649962, 30654982, 30664002, 30667242, 30673962, 30678984, 30685256, 30690248, 30699512, 30702152, 30711260] 10019 30516902 = some 30711260 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_10083 : CheckedPrefix 10083 30906980 :=
  extend_prefix prefix_through_10051 (show checkRows [30715556, 30722252, 30726812, 30734852, 30738196, 30748052, 30752928, 30758664, 30762680, 30772740, 30775764, 30785452, 30790060, 30794860, 30799168, 30809234, 30812586, 30822654, 30826398, 30833094, 30838126, 30846754, 30849922, 30857122, 30861682, 30868398, 30873436, 30883514, 30885818, 30895290, 30900260, 30906980] 10051 30711260 = some 30906980 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_10115 : CheckedPrefix 10115 31102826 :=
  extend_prefix prefix_through_10083 (show checkRows [30912020, 30920084, 30923364, 30931164, 30935772, 30942036, 30946068, 30956158, 30959406, 30969498, 30973782, 30979158, 30984198, 30993834, 30996714, 31006812, 31010812, 31015996, 31021046, 31031148, 31034508, 31042236, 31047096, 31053828, 31057932, 31067112, 31069800, 31079910, 31084902, 31091642, 31096298, 31102826] 10083 30906980 = some 31102826 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_10147 : CheckedPrefix 10147 31301366 :=
  extend_prefix prefix_through_10115 (show checkRows [31106186, 31116086, 31121144, 31127888, 31131408, 31141152, 31144032, 31153912, 31158972, 31164372, 31169292, 31177932, 31181292, 31189968, 31194016, 31200136, 31204872, 31215004, 31218376, 31226480, 31230800, 31237280, 31242176, 31252314, 31254810, 31264950, 31269550, 31275094, 31280150, 31288262, 31291430, 31301366] 10115 31102826 = some 31301366 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_10179 : CheckedPrefix 10179 31497338 :=
  extend_prefix prefix_through_10147 (show checkRows [31306238, 31312574, 31315934, 31326084, 31329396, 31337796, 31342872, 31348280, 31353356, 31362056, 31365440, 31375598, 31379630, 31386398, 31391478, 31401640, 31404280, 31411912, 31416136, 31422912, 31427712, 31437880, 31440568, 31449280, 31454364, 31461144, 31466230, 31473430, 31476758, 31486934, 31491290, 31497338] 10147 31301366 = some 31497338 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_10211 : CheckedPrefix 10211 31697558 :=
  extend_prefix prefix_through_10179 (show checkRows [31501402, 31511582, 31514974, 31524542, 31529294, 31533902, 31538522, 31548482, 31551866, 31561590, 31565662, 31572214, 31576246, 31586438, 31589834, 31597986, 31603082, 31609202, 31614300, 31622580, 31625140, 31635240, 31640340, 31646748, 31651848, 31659336, 31662252, 31672228, 31676708, 31683268, 31687348, 31697558] 10179 31497338 = some 31697558 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_10243 : CheckedPrefix 10243 31896018 :=
  extend_prefix prefix_through_10211 (show checkRows [31700726, 31709474, 31714580, 31720004, 31725108, 31734708, 31737828, 31747108, 31750564, 31757376, 31762200, 31772422, 31775782, 31783942, 31789054, 31794886, 31799998, 31809982, 31812382, 31821814, 31826926, 31833730, 31837762, 31845506, 31848914, 31858770, 31863888, 31870712, 31874808, 31882368, 31885776, 31896018] 10211 31697558 = some 31896018 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_10275 : CheckedPrefix 10275 32094754 :=
  extend_prefix prefix_through_10243 (show checkRows [31900722, 31906178, 31911146, 31921392, 31924272, 31934208, 31938208, 31944544, 31949184, 31959436, 31962852, 31969860, 31974980, 31981268, 31986152, 31996410, 31999002, 32008902, 32013294, 32019494, 32024622, 32032830, 32036078, 32046344, 32051144, 32056976, 32060720, 32070990, 32074382, 32084654, 32089314, 32094754] 10243 31896018 = some 32094754 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_10307 : CheckedPrefix 10307 32296002 :=
  extend_prefix prefix_through_10275 (show checkRows [32099146, 32109142, 32112562, 32122282, 32126378, 32132890, 32137882, 32145946, 32149370, 32156410, 32161378, 32168182, 32173318, 32183606, 32185958, 32195958, 32200878, 32207502, 32212648, 32220488, 32223368, 32232188, 32237048, 32243912, 32247992, 32258292, 32261492, 32271794, 32276018, 32281490, 32286642, 32296002] 10275 32094754 = some 32296002 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_10339 : CheckedPrefix 10339 32497078 :=
  extend_prefix prefix_through_10307 (show checkRows [32299434, 32308794, 32312914, 32318794, 32323946, 32334258, 32337678, 32345926, 32351082, 32357562, 32361522, 32371218, 32373906, 32384226, 32388978, 32395458, 32400386, 32407346, 32410786, 32420642, 32425802, 32432042, 32436170, 32446500, 32449380, 32459712, 32464878, 32469870, 32474478, 32484814, 32488258, 32497078] 10307 32296002 = some 32497078 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_10371 : CheckedPrefix 10371 32697700 :=
  extend_prefix prefix_through_10339 (show checkRows [32500758, 32507634, 32512804, 32523146, 32526586, 32534858, 32539286, 32546182, 32550934, 32561074, 32563714, 32573114, 32578282, 32583658, 32588638, 32596414, 32599862, 32610218, 32615396, 32622296, 32625752, 32635304, 32638424, 32648504, 32653684, 32659204, 32664244, 32673124, 32676580, 32686948, 32690788, 32697700] 10339 32497078 = some 32697700 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_10403 : CheckedPrefix 10403 32901260 :=
  extend_prefix prefix_through_10371 (show checkRows [32702884, 32711684, 32714276, 32722476, 32727660, 32734572, 32739760, 32749936, 32752688, 32761580, 32766564, 32773484, 32778124, 32786044, 32789500, 32798332, 32802700, 32809624, 32813776, 32824166, 32827622, 32837450, 32842646, 32846966, 32851894, 32861974, 32865438, 32875836, 32879676, 32886608, 32891060, 32901260] 10371 32697700 = some 32901260 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_10435 : CheckedPrefix 10435 33103198 :=
  extend_prefix prefix_through_10403 (show checkRows [32904524, 32912844, 32917464, 32924400, 32929600, 32938516, 32941284, 32951308, 32956204, 32962540, 32967580, 32975908, 32978788, 32988248, 32993456, 33000056, 33004216, 33014008, 33017464, 33026392, 33031600, 33037120, 33041920, 33052346, 33055466, 33065894, 33069446, 33075926, 33081110, 33091542, 33094854, 33103198] 10403 32901260 = some 33103198 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_10467 : CheckedPrefix 10467 33304714 :=
  extend_prefix prefix_through_10435 (show checkRows [33108414, 33114294, 33119190, 33127830, 33130518, 33140710, 33145682, 33152526, 33156990, 33165342, 33168822, 33178902, 33184118, 33190922, 33194522, 33203474, 33206642, 33217094, 33222320, 33227440, 33232664, 33243120, 33246072, 33256530, 33260706, 33267026, 33272256, 33282718, 33286174, 33292510, 33297742, 33304714] 10435 33103198 = some 33304714 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_10499 : CheckedPrefix 10499 33511434 :=
  extend_prefix prefix_through_10467 (show checkRows [33309946, 33319522, 33322306, 33332458, 33336298, 33343278, 33348514, 33356874, 33360330, 33370806, 33375486, 33381462, 33385622, 33395834, 33399326, 33408846, 33414086, 33419654, 33424106, 33434592, 33437760, 33447616, 33451808, 33458240, 33463280, 33472268, 33475388, 33483780, 33488900, 33495896, 33500936, 33511434] 10467 33304714 = some 33511434 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_10531 : CheckedPrefix 10531 33715240 :=
  extend_prefix prefix_through_10499 (show checkRows [33513834, 33524334, 33529438, 33536422, 33541222, 33548822, 33552086, 33560510, 33565550, 33572270, 33576470, 33586502, 33589958, 33600470, 33604970, 33610570, 33615330, 33625026, 33628530, 33638826, 33643018, 33648994, 33654254, 33664142, 33667646, 33676046, 33681014, 33687174, 33691590, 33702118, 33704710, 33715240] 10499 33511434 = some 33715240 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_10563 : CheckedPrefix 10563 33918884 :=
  extend_prefix prefix_through_10531 (show checkRows [33720504, 33727524, 33732540, 33739596, 33743100, 33753340, 33758120, 33765140, 33768980, 33779312, 33782312, 33792032, 33797296, 33802480, 33807752, 33818048, 33821552, 33829712, 33833912, 33840944, 33846216, 33856536, 33860052, 33868492, 33872524, 33878860, 33884138, 33894696, 33897256, 33907580, 33912860, 33918884] 10531 33715240 = some 33918884 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_10595 : CheckedPrefix 10595 34124046 :=
  extend_prefix prefix_through_10563 (show checkRows [33923852, 33932300, 33935816, 33946382, 33951662, 33958142, 33961742, 33971042, 33974562, 33984930, 33989890, 33995410, 34000690, 34009750, 34013110, 34023470, 34027518, 34034570, 34038890, 34048898, 34051922, 34059986, 34065134, 34072190, 34077482, 34088070, 34090886, 34099334, 34104614, 34110974, 34116270, 34124046] 10563 33918884 = some 34124046 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_10627 : CheckedPrefix 10627 34331354 :=
  extend_prefix prefix_through_10595 (show checkRows [34127574, 34138170, 34142706, 34149770, 34153930, 34164530, 34167770, 34177890, 34182690, 34187490, 34192792, 34203398, 34206470, 34216976, 34221216, 34228236, 34232772, 34243384, 34246744, 34254424, 34259728, 34266804, 34272112, 34280752, 34283536, 34292608, 34297760, 34304840, 34310088, 34318088, 34320728, 34331354] 10595 34124046 = some 34331354 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_10659 : CheckedPrefix 10659 34538314 :=
  extend_prefix prefix_through_10627 (show checkRows [34336666, 34343746, 34347994, 34358624, 34362160, 34370980, 34375876, 34381540, 34386856, 34396516, 34400044, 34410682, 34414138, 34421230, 34426222, 34436470, 34440014, 34448526, 34453848, 34459464, 34464304, 34474468, 34477268, 34487918, 34493242, 34500106, 34504666, 34513186, 34516642, 34527298, 34532554, 34538314] 10627 34331354 = some 34538314 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_10691 : CheckedPrefix 10691 34748006 :=
  extend_prefix prefix_through_10659 (show checkRows [34542154, 34551286, 34554838, 34565500, 34570540, 34576156, 34581488, 34592154, 34595178, 34605574, 34609414, 34616526, 34621454, 34631294, 34634846, 34642046, 34647038, 34654154, 34659194, 34669634, 34672450, 34682150, 34686686, 34693802, 34699142, 34707686, 34710950, 34721636, 34726948, 34733044, 34737316, 34748006] 10659 34538314 = some 34748006 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_10723 : CheckedPrefix 10723 34956838 :=
  extend_prefix prefix_through_10691 (show checkRows [34751246, 34761038, 34766384, 34771664, 34776224, 34786340, 34789904, 34799768, 34804008, 34810728, 34816078, 34824358, 34827910, 34836470, 34841670, 34848558, 34853910, 34864618, 34866922, 34877632, 34882528, 34889668, 34894528, 34903096, 34906408, 34915588, 34920692, 34927820, 34932044, 34942544, 34946116, 34956838] 10691 34748006 = some 34956838 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_10755 : CheckedPrefix 10755 35162804 :=
  extend_prefix prefix_through_10723 (show checkRows [34961422, 34966222, 34971382, 34981462, 34985014, 34995742, 34999774, 35005822, 35011186, 35021918, 35025494, 35033558, 35038358, 35045510, 35049686, 35060424, 35063272, 35073524, 35078724, 35085884, 35090876, 35098220, 35101784, 35111544, 35116916, 35124080, 35128280, 35138192, 35141264, 35152016, 35157092, 35162804] 10723 34956838 = some 35162804 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_10787 : CheckedPrefix 10787 35373792 :=
  extend_prefix prefix_through_10755 (show checkRows [35168180, 35178560, 35181800, 35190536, 35194824, 35201544, 35206924, 35217412, 35220580, 35229188, 35233796, 35240708, 35246084, 35255764, 35258628, 35269398, 35274782, 35280614, 35286000, 35294600, 35298184, 35308120, 35313176, 35320360, 35323720, 35334500, 35338088, 35348568, 35353944, 35359688, 35365080, 35373792] 10755 35162804 = some 35373792 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_10819 : CheckedPrefix 10819 35584242 :=
  extend_prefix prefix_through_10787 (show checkRows [35377152, 35387940, 35391876, 35398356, 35403396, 35413896, 35416968, 35425032, 35430428, 35437388, 35442786, 35453584, 35456464, 35465716, 35470616, 35477240, 35482424, 35491064, 35494664, 35505264, 35509872, 35517072, 35521120, 35531344, 35534672, 35544492, 35549898, 35554794, 35559786, 35570202, 35573802, 35584242] 10787 35373792 = some 35584242 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_10851 : CheckedPrefix 10851 35793152 :=
  extend_prefix prefix_through_10819 (show checkRows [35588562, 35595774, 35600406, 35611014, 35614214, 35622854, 35628266, 35635466, 35640878, 35648942, 35651678, 35662508, 35667916, 35674780, 35680196, 35688036, 35691060, 35701896, 35707314, 35714538, 35718858, 35729370, 35732682, 35741970, 35747390, 35753150, 35757630, 35768476, 35772060, 35782320, 35785920, 35793152] 10819 35584242 = some 35793152 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_10883 : CheckedPrefix 10883 36006796 :=
  extend_prefix prefix_through_10851 (show checkRows [35798576, 35809428, 35812992, 35820960, 35826064, 35831584, 35836864, 35847722, 35850602, 35861462, 35866892, 35873612, 35878220, 35886540, 35890160, 35901026, 35905346, 35912590, 35916934, 35926246, 35929846, 35940506, 35945942, 35951542, 35956978, 35967634, 35970658, 35979898, 35983994, 35990474, 35995914, 36006796] 10851 35793152 = some 36006796 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_10915 : CheckedPrefix 10915 36217062 :=
  extend_prefix prefix_through_10883 (show checkRows [36010420, 36017860, 36023302, 36030142, 36035582, 36046470, 36049110, 36060000, 36064656, 36071916, 36076932, 36085644, 36089260, 36099500, 36104948, 36111140, 36115460, 36125360, 36128792, 36139694, 36144846, 36150654, 36154974, 36165030, 36168630, 36179538, 36183898, 36191170, 36195970, 36205318, 36208710, 36217062] 10883 36006796 = some 36217062 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_10947 : CheckedPrefix 10947 36428874 :=
  extend_prefix prefix_through_10915 (show checkRows [36222518, 36229790, 36235094, 36245774, 36248078, 36258770, 36264062, 36270662, 36276122, 36284042, 36287678, 36297002, 36302458, 36309742, 36314110, 36324382, 36328022, 36337766, 36341966, 36347798, 36353262, 36364198, 36367842, 36378780, 36383148, 36389388, 36394858, 36405418, 36408874, 36416794, 36421834, 36428874] 10915 36217062 = some 36428874 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_10979 : CheckedPrefix 10979 36644936 :=
  extend_prefix prefix_through_10947 (show checkRows [36433098, 36444046, 36446926, 36457598, 36462926, 36470222, 36475698, 36483186, 36486466, 36497422, 36502900, 36509620, 36513972, 36524724, 36527748, 36538116, 36543596, 36548972, 36554454, 36564414, 36568062, 36577458, 36581842, 36588706, 36593746, 36604718, 36608198, 36616958, 36621662, 36628978, 36633958, 36644936] 10947 36428874 = some 36644936 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_11011 : CheckedPrefix 11011 36857162 :=
  extend_prefix prefix_through_10979 (show checkRows [36647816, 36658580, 36663476, 36669740, 36675228, 36683340, 36687000, 36697986, 36703266, 36709746, 36713490, 36724074, 36727722, 36738714, 36743950, 36749806, 36755302, 36764722, 36768034, 36778370, 36782370, 36789282, 36794782, 36805784, 36808904, 36817304, 36822806, 36830138, 36835514, 36846314, 36849242, 36857162] 10979 36644936 = some 36857162 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_11043 : CheckedPrefix 11043 37071236 :=
  extend_prefix prefix_through_11011 (show checkRows [36862666, 36870006, 36875512, 36884320, 36887776, 36898292, 36903008, 36910352, 36914384, 36925196, 36928516, 36939316, 36944308, 36949348, 36954676, 36965702, 36969374, 36980094, 36984502, 36991854, 36996558, 37005838, 37009510, 37018334, 37023614, 37030382, 37035900, 37044756, 37047572, 37058372, 37063892, 37071236] 11011 36857162 = some 37071236 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_11075 : CheckedPrefix 11075 37287710 :=
  extend_prefix prefix_through_11043 (show checkRows [37076236, 37084884, 37088028, 37099074, 37104594, 37111650, 37115490, 37126242, 37129914, 37139382, 37144908, 37150188, 37155708, 37166764, 37170220, 37181278, 37185022, 37192390, 37197920, 37207424, 37211104, 37219952, 37224972, 37230732, 37236264, 37247332, 37250212, 37261282, 37266786, 37274166, 37278870, 37287710] 11043 37071236 = some 37287710 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_11107 : CheckedPrefix 11107 37503606 :=
  extend_prefix prefix_through_11075 (show checkRows [37291070, 37300430, 37305750, 37313130, 37317546, 37327038, 37330730, 37341812, 37346996, 37352900, 37358180, 37369266, 37372146, 37382370, 37386802, 37394194, 37399530, 37410622, 37414234, 37421818, 37427002, 37434346, 37439686, 37449766, 37452646, 37463078, 37467398, 37474798, 37480334, 37489214, 37492910, 37503606] 11075 37287710 = some 37503606 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_11139 : CheckedPrefix 11139 37718196 :=
  extend_prefix prefix_through_11107 (show checkRows [37509158, 37515230, 37519230, 37530030, 37533726, 37544838, 37550394, 37555578, 37560330, 37571446, 37574902, 37586020, 37590436, 37597156, 37602568, 37612060, 37615732, 37624532, 37630094, 37637510, 37642598, 37653338, 37655834, 37666964, 37671804, 37679220, 37684476, 37692796, 37696380, 37705452, 37711020, 37718196] 11107 37503606 = some 37718196 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_11171 : CheckedPrefix 11171 37937040 :=
  extend_prefix prefix_through_11139 (show checkRows [37722644, 37732916, 37736624, 37746744, 37751496, 37757432, 37763004, 37773924, 37777636, 37788784, 37793224, 37799488, 37804608, 37815156, 37818276, 37826724, 37832300, 37839736, 37844512, 37855670, 37858550, 37869710, 37875290, 37882610, 37888190, 37894910, 37898630, 37908926, 37914494, 37921406, 37925870, 37937040] 11139 37718196 = some 37937040 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_11203 : CheckedPrefix 11203 38155414 :=
  extend_prefix prefix_through_11171 (show checkRows [37940064, 37951236, 37956636, 37962556, 37967596, 37978772, 37982336, 37991912, 37995944, 38003396, 38008986, 38019906, 38023618, 38032562, 38036978, 38043698, 38049290, 38060246, 38063222, 38073482, 38079074, 38084834, 38090210, 38099162, 38102882, 38114078, 38119158, 38126622, 38130462, 38141154, 38144886, 38155414] 11171 37937040 = some 38155414 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_11235 : CheckedPrefix 11235 38369858 :=
  extend_prefix prefix_through_11203 (show checkRows [38161014, 38166918, 38172078, 38181678, 38185406, 38195586, 38199762, 38206962, 38212566, 38223778, 38226946, 38235914, 38241514, 38248990, 38254450, 38264794, 38267354, 38276930, 38282330, 38289386, 38294666, 38303626, 38307366, 38318382, 38323182, 38330238, 38334726, 38344926, 38348382, 38359330, 38364770, 38369858] 11203 38155414 = some 38369858 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_11267 : CheckedPrefix 11267 38591970 :=
  extend_prefix prefix_through_11235 (show checkRows [38375370, 38385930, 38389674, 38400912, 38405392, 38412880, 38417200, 38428442, 38432186, 38440442, 38446064, 38453192, 38458376, 38468012, 38471012, 38482262, 38487638, 38494238, 38499518, 38508518, 38511686, 38522942, 38528126, 38535578, 38540074, 38551334, 38555086, 38564734, 38569854, 38575854, 38581314, 38591970] 11235 38369858 = some 38591970 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_11299 : CheckedPrefix 11299 38811436 :=
  extend_prefix prefix_through_11267 (show checkRows [38595714, 38606734, 38610430, 38616958, 38622590, 38633862, 38637618, 38645618, 38651254, 38657662, 38663300, 38674578, 38677522, 38688386, 38694026, 38701546, 38705866, 38714506, 38717746, 38729032, 38734280, 38741560, 38746072, 38755744, 38759504, 38770284, 38775930, 38781930, 38787562, 38796922, 38800138, 38811436] 11267 38591970 = some 38811436 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_11331 : CheckedPrefix 11331 39030614 :=
  extend_prefix prefix_through_11299 (show checkRows [38815916, 38823448, 38829098, 38840186, 38843930, 38850842, 38856494, 38864030, 38869150, 38880154, 38882842, 38894152, 38898952, 38906476, 38912132, 38920772, 38924292, 38935608, 38941266, 38947146, 38951658, 38962978, 38966434, 38976730, 38982058, 38988058, 38992906, 39003946, 39007658, 39018986, 39023066, 39030614] 11299 38811436 = some 39030614 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_11363 : CheckedPrefix 11363 39251932 :=
  extend_prefix prefix_through_11331 (show checkRows [39036278, 39045986, 39049762, 39058826, 39064010, 39071566, 39077234, 39087090, 39089682, 39099982, 39105494, 39112622, 39118286, 39127358, 39130958, 39140678, 39146350, 39153262, 39157782, 39169132, 39172492, 39183844, 39188704, 39194752, 39200064, 39211104, 39214884, 39225900, 39230380, 39236860, 39241612, 39251932] 11331 39030614 = some 39251932 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_11395 : CheckedPrefix 11395 39473632 :=
  extend_prefix prefix_through_11363 (show checkRows [39255716, 39264804, 39270486, 39278046, 39282750, 39294118, 39297142, 39308294, 39313978, 39321082, 39326142, 39333342, 39337086, 39348066, 39353754, 39361338, 39365882, 39376646, 39379886, 39391268, 39396956, 39402236, 39407928, 39419064, 39422520, 39432276, 39436500, 39444092, 39449724, 39461116, 39464896, 39473632] 11363 39251932 = some 39473632 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_11427 : CheckedPrefix 11427 39693972 :=
  extend_prefix prefix_through_11395 (show checkRows [39477952, 39485232, 39490752, 39502150, 39505030, 39515542, 39521242, 39527722, 39533422, 39542542, 39546342, 39555942, 39561222, 39568826, 39572714, 39584124, 39587916, 39599116, 39604372, 39610452, 39616156, 39625900, 39629340, 39640140, 39644700, 39652152, 39657862, 39669284, 39672356, 39681476, 39686964, 39693972] 11395 39473632 = some 39693972 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_11459 : CheckedPrefix 11459 39917370 :=
  extend_prefix prefix_through_11427 (show checkRows [39699684, 39710064, 39713088, 39722328, 39728040, 39735384, 39741100, 39750244, 39754052, 39765488, 39770024, 39777224, 39781064, 39791816, 39795628, 39807070, 39812790, 39817974, 39823542, 39834988, 39838732, 39850074, 39854634, 39861554, 39866450, 39877010, 39880618, 39889354, 39895050, 39902178, 39907554, 39917370] 11427 39693972 = some 39917370 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_11491 : CheckedPrefix 11491 40142824 :=
  extend_prefix prefix_through_11459 (show checkRows [39920410, 39931642, 39936842, 39944482, 39950210, 39959378, 39962402, 39973868, 39979388, 39987032, 39991352, 40002822, 40006630, 40015510, 40021246, 40027006, 40032406, 40043362, 40047186, 40057770, 40061610, 40069002, 40074742, 40086224, 40089584, 40098768, 40104510, 40111062, 40116790, 40128278, 40131334, 40142824] 11459 39917370 = some 40142824 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_11523 : CheckedPrefix 11523 40364340 :=
  extend_prefix prefix_through_11491 (show checkRows [40147816, 40155472, 40160392, 40168312, 40172136, 40183632, 40189380, 40197044, 40201444, 40210804, 40214584, 40226086, 40231830, 40237398, 40242618, 40253778, 40257042, 40267858, 40272458, 40280126, 40285878, 40296966, 40300566, 40308294, 40314050, 40321010, 40326314, 40337832, 40340904, 40352104, 40357036, 40364340] 11491 40142824 = some 40364340 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_11555 : CheckedPrefix 11555 40590272 :=
  extend_prefix prefix_through_11523 (show checkRows [40369884, 40379084, 40382668, 40394194, 40399394, 40405874, 40410482, 40421114, 40424834, 40435742, 40441358, 40447502, 40452398, 40463714, 40467554, 40478034, 40482642, 40490334, 40495878, 40505094, 40508550, 40517782, 40523282, 40530974, 40536746, 40548294, 40550694, 40562244, 40567716, 40575416, 40581032, 40590272] 11523 40364340 = some 40590272 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_11587 : CheckedPrefix 11587 40814466 :=
  extend_prefix prefix_through_11555 (show checkRows [40594088, 40603160, 40608938, 40616642, 40620994, 40631494, 40635174, 40646334, 40651206, 40657350, 40663132, 40674388, 40678228, 40689272, 40693496, 40699544, 40704784, 40716124, 40719976, 40729216, 40735000, 40742232, 40747188, 40758766, 40761838, 40773070, 40778860, 40785340, 40791100, 40799020, 40802880, 40814466] 11555 40590272 = some 40814466 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_11619 : CheckedPrefix 11619 41039248 :=
  extend_prefix prefix_through_11587 (show checkRows [40820258, 40827982, 40832302, 40843654, 40846822, 40858414, 40863214, 40869390, 40874718, 40886314, 40890178, 40900114, 40904594, 40912322, 40918122, 40929402, 40933266, 40941666, 40946634, 40954122, 40959922, 40969858, 40972882, 40983794, 40989598, 40996150, 41001956, 41010756, 41014276, 41025892, 41031508, 41039248] 11587 40814466 = some 41039248 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_11651 : CheckedPrefix 11651 41266244 :=
  extend_prefix prefix_through_11619 (show checkRows [41043184, 41054804, 41058356, 41069724, 41075532, 41081532, 41087344, 41096344, 41099800, 41111000, 41115648, 41123400, 41129208, 41140840, 41144152, 41152696, 41158512, 41166252, 41171312, 41182736, 41185808, 41195780, 41201600, 41209360, 41214960, 41223664, 41227540, 41238556, 41243164, 41250204, 41254844, 41266244] 11619 41039248 = some 41266244 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_11683 : CheckedPrefix 11683 41494196 :=
  extend_prefix prefix_through_11651 (show checkRows [41270124, 41281464, 41287290, 41292474, 41297994, 41309650, 41313346, 41324786, 41328946, 41335810, 41340514, 41351962, 41355850, 41365178, 41370686, 41378462, 41384294, 41394290, 41397394, 41407994, 41413826, 41421602, 41426978, 41436298, 41439610, 41451286, 41457124, 41464420, 41469028, 41480708, 41484188, 41494196] 11651 41266244 = some 41494196 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_11715 : CheckedPrefix 11715 41718174 :=
  extend_prefix prefix_through_11683 (show checkRows [41499740, 41505500, 41511342, 41521422, 41525310, 41536998, 41540982, 41548758, 41554374, 41564994, 41568890, 41578242, 41583618, 41590290, 41596138, 41607836, 41610716, 41622416, 41628266, 41635810, 41640130, 41649490, 41653390, 41664566, 41670418, 41678218, 41682898, 41692894, 41696734, 41706718, 41712574, 41718174] 11683 41494196 = some 41718174 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_11747 : CheckedPrefix 11747 41950102 :=
  extend_prefix prefix_through_11715 (show checkRows [41723774, 41735490, 41738730, 41750448, 41755120, 41762932, 41768792, 41779880, 41783784, 41791704, 41796504, 41804316, 41810172, 41821548, 41824364, 41836094, 41841110, 41848930, 41854796, 41864180, 41868068, 41878628, 41884496, 41890544, 41895232, 41906716, 41910388, 41922130, 41927986, 41934034, 41939062, 41950102] 11715 41718174 = some 41950102 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_11779 : CheckedPrefix 11779 42179926 :=
  extend_prefix prefix_through_11747 (show checkRows [41953622, 41964962, 41969562, 41977394, 41982770, 41992274, 41996186, 42005586, 42011462, 42019298, 42025176, 42035856, 42038544, 42049668, 42055548, 42063384, 42068888, 42077528, 42081272, 42091112, 42096992, 42104836, 42109076, 42120620, 42124508, 42136028, 42140900, 42147140, 42152772, 42164548, 42168148, 42179926] 11747 41950102 = some 42179926 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_11811 : CheckedPrefix 11811 42405952 :=
  extend_prefix prefix_through_11779 (show checkRows [42184246, 42190006, 42195718, 42207500, 42211420, 42220844, 42226584, 42234440, 42239480, 42251268, 42254388, 42265260, 42270540, 42278400, 42284296, 42292360, 42296288, 42307788, 42313324, 42320452, 42325092, 42336892, 42340252, 42350332, 42355756, 42362044, 42367946, 42379752, 42383592, 42393672, 42398392, 42405952] 11779 42179926 = some 42405952 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_11843 : CheckedPrefix 11843 42639374 :=
  extend_prefix prefix_through_11811 (show checkRows [42411856, 42423668, 42427228, 42436060, 42441100, 42448300, 42453880, 42465424, 42468560, 42480380, 42486012, 42492756, 42498660, 42507060, 42510948, 42522774, 42528686, 42536570, 42540314, 42552144, 42555728, 42567560, 42573320, 42579608, 42584968, 42594472, 42598416, 42610254, 42614862, 42622754, 42628454, 42639374] 11811 42405952 = some 42639374 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_11875 : CheckedPrefix 11875 42867686 :=
  extend_prefix prefix_through_11843 (show checkRows [42642686, 42651662, 42657584, 42664744, 42670664, 42681544, 42684664, 42694816, 42700740, 42708624, 42714550, 42724030, 42727486, 42739106, 42743726, 42751382, 42756118, 42767542, 42771490, 42783352, 42789280, 42794656, 42800224, 42812090, 42815786, 42825626, 42830370, 42838278, 42843270, 42854730, 42858686, 42867686] 11843 42639374 = some 42867686 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_11907 : CheckedPrefix 11907 43098264 :=
  extend_prefix prefix_through_11875 (show checkRows [42873622, 42881254, 42887192, 42897368, 42900248, 42912020, 42917492, 42924916, 42930856, 42940360, 42943744, 42955630, 42961566, 42969486, 42973966, 42984086, 42988046, 42998234, 43003850, 43009610, 43015554, 43027450, 43031410, 43043074, 43046914, 43054846, 43060246, 43072148, 43075988, 43085508, 43091460, 43098264] 11875 42867686 = some 43098264 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_11939 : CheckedPrefix 11939 43332382 :=
  extend_prefix prefix_through_11907 (show checkRows [43103736, 43115644, 43118812, 43130404, 43136356, 43143196, 43147948, 43157476, 43161436, 43172636, 43178436, 43186052, 43190788, 43200148, 43204120, 43216042, 43221442, 43227682, 43233490, 43245416, 43248776, 43260476, 43265244, 43272924, 43278540, 43290472, 43293928, 43301128, 43307080, 43314648, 43320444, 43332382] 11907 43098264 = some 43332382 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_11971 : CheckedPrefix 11971 43565590 :=
  extend_prefix prefix_through_11939 (show checkRows [43335550, 43347490, 43352602, 43360558, 43366526, 43376078, 43379678, 43390694, 43396406, 43403222, 43407982, 43418350, 43422286, 43434238, 43440034, 43446402, 43451442, 43462302, 43466286, 43478244, 43482468, 43490424, 43496404, 43506652, 43510636, 43520204, 43525964, 43533940, 43539060, 43551028, 43553620, 43565590] 11939 43332382 = some 43565590 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_12003 : CheckedPrefix 12003 43796790 :=
  extend_prefix prefix_through_11971 (show checkRows [43571350, 43578694, 43584680, 43594240, 43598224, 43607968, 43613792, 43621052, 43625836, 43637816, 43641808, 43653248, 43658336, 43664224, 43669744, 43681730, 43685618, 43696958, 43701278, 43708118, 43714110, 43725858, 43729854, 43739446, 43745442, 43753002, 43758138, 43769058, 43772258, 43783158, 43788790, 43796790] 11971 43565590 = some 43796790 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_12035 : CheckedPrefix 12035 44030062 :=
  extend_prefix prefix_through_12003 (show checkRows [43802790, 43811022, 43814718, 43826724, 43832340, 43840344, 43845144, 43857154, 43860034, 43871714, 43877720, 43884056, 43890056, 43901816, 43905820, 43915420, 43920220, 43928232, 43934242, 43945162, 43949146, 43957786, 43962934, 43970494, 43976254, 43987738, 43990938, 44002690, 44008578, 44015418, 44020878, 44030062] 12003 43796790 = some 44030062 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_12067 : CheckedPrefix 12067 44265460 :=
  extend_prefix prefix_through_12035 (show checkRows [44033774, 44045810, 44051354, 44059378, 44063410, 44075450, 44079446, 44091488, 44097508, 44103268, 44108956, 44119276, 44123276, 44135324, 44140124, 44147468, 44153188, 44164516, 44167876, 44177516, 44182956, 44190992, 44197020, 44208660, 44211828, 44222160, 44227992, 44236032, 44241408, 44250480, 44254500, 44265460] 12035 44030062 = some 44265460 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_12099 : CheckedPrefix 12099 44500178 :=
  extend_prefix prefix_through_12067 (show checkRows [44270620, 44278612, 44283092, 44295162, 44299178, 44311250, 44317286, 44322566, 44328602, 44339738, 44343338, 44355114, 44359914, 44367966, 44373138, 44384898, 44388642, 44398306, 44404348, 44411836, 44417876, 44427236, 44430116, 44441988, 44448032, 44455760, 44461806, 44471086, 44474542, 44486638, 44492402, 44500178] 12067 44265460 = some 44500178 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_12131 : CheckedPrefix 12131 44736094 :=
  extend_prefix prefix_through_12099 (show checkRows [44504578, 44516678, 44520710, 44529782, 44535414, 44541846, 44547898, 44560004, 44564036, 44576144, 44580272, 44587592, 44593640, 44605752, 44609784, 44619472, 44625040, 44631952, 44637856, 44649974, 44653174, 44663734, 44668774, 44676838, 44682022, 44691622, 44695486, 44707366, 44713414, 44720854, 44725702, 44736094] 12099 44500178 = some 44736094 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_12163 : CheckedPrefix 12163 44974646 :=
  extend_prefix prefix_through_12131 (show checkRows [44740126, 44751146, 44757212, 44763676, 44769436, 44781292, 44784556, 44796436, 44801284, 44808844, 44814436, 44826578, 44830098, 44838402, 44844474, 44852570, 44858642, 44870790, 44874030, 44885734, 44890774, 44898874, 44904790, 44912470, 44916518, 44928674, 44934752, 44941664, 44946272, 44958432, 44962484, 44974646] 12131 44736094 = some 44974646 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_12195 : CheckedPrefix 12195 45207418 :=
  extend_prefix prefix_through_12163 (show checkRows [44980726, 44987206, 44991886, 45003524, 45007268, 45019112, 45023976, 45032088, 45037784, 45047720, 45051776, 45061496, 45067576, 45074776, 45080864, 45092384, 45095072, 45106304, 45112394, 45120194, 45126282, 45136026, 45140082, 45150522, 45156042, 45163658, 45168234, 45180186, 45184218, 45196186, 45200938, 45207418] 12163 44974646 = some 45207418 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_12227 : CheckedPrefix 12227 45448348 :=
  extend_prefix prefix_through_12195 (show checkRows [45213514, 45225710, 45229526, 45240606, 45245406, 45252294, 45258394, 45270596, 45274628, 45284388, 45290116, 45297604, 45302788, 45314548, 45317428, 45329638, 45335518, 45343174, 45349054, 45357406, 45361470, 45373026, 45378946, 45387090, 45391506, 45402506, 45405962, 45417450, 45423530, 45430010, 45436122, 45448348] 12195 45207418 = some 45448348 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_12259 : CheckedPrefix 12259 45685548 :=
  extend_prefix prefix_through_12227 (show checkRows [45452420, 45462896, 45467784, 45475884, 45481404, 45492684, 45496760, 45506544, 45511296, 45519452, 45525332, 45537570, 45540642, 45552882, 45559002, 45565242, 45571362, 45580722, 45584466, 45596346, 45602466, 45610626, 45614826, 45627076, 45631156, 45643408, 45648968, 45655016, 45661128, 45670920, 45674988, 45685548] 12227 45448348 = some 45685548 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_12291 : CheckedPrefix 12291 45923918 :=
  extend_prefix prefix_through_12259 (show checkRows [45690444, 45698364, 45704494, 45716756, 45720212, 45729092, 45735224, 45742952, 45749084, 45761352, 45764616, 45775128, 45780696, 45788876, 45794348, 45804148, 45807748, 45820024, 45825280, 45833464, 45838360, 45850640, 45854512, 45866552, 45872456, 45877640, 45883782, 45894942, 45899038, 45911326, 45916238, 45923918] 12259 45685548 = some 45923918 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_12323 : CheckedPrefix 12323 46166042 :=
  extend_prefix prefix_through_12291 (show checkRows [45929174, 45940802, 45944894, 45954726, 45960550, 45968746, 45973786, 45984286, 45987486, 45999786, 46005936, 46014132, 46020276, 46029604, 46033108, 46044988, 46050748, 46058188, 46063108, 46074460, 46078348, 46088896, 46094876, 46101436, 46107592, 46119688, 46123792, 46135888, 46139728, 46147720, 46153720, 46166042] 12291 45923918 = some 46166042 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_12355 : CheckedPrefix 12355 46402392 :=
  extend_prefix prefix_through_12323 (show checkRows [46169786, 46178746, 46184908, 46191940, 46197748, 46210076, 46213340, 46223780, 46229944, 46238164, 46243444, 46253308, 46257404, 46268636, 46274576, 46282784, 46287712, 46297792, 46301312, 46313654, 46319822, 46326398, 46332570, 46344916, 46348444, 46360508, 46364828, 46372660, 46378804, 46390024, 46393944, 46402392] 12323 46166042 = some 46402392 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_12387 : CheckedPrefix 12387 46643018 :=
  extend_prefix prefix_through_12355 (show checkRows [46408568, 46416800, 46422776, 46434392, 46437656, 46449708, 46455000, 46462584, 46468184, 46478072, 46482176, 46494312, 46500488, 46506968, 46511912, 46524056, 46528176, 46540548, 46546444, 46552444, 46557052, 46569428, 46573552, 46585930, 46590874, 46599126, 46605126, 46615206, 46619238, 46629142, 46634762, 46643018] 12355 46402392 = some 46643018 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_12419 : CheckedPrefix 12419 46886280 :=
  extend_prefix prefix_through_12387 (show checkRows [46648850, 46660274, 46663058, 46675448, 46681640, 46689416, 46695612, 46705116, 46709244, 46718484, 46724682, 46732946, 46737746, 46750146, 46753890, 46766058, 46771362, 46777970, 46784172, 46795908, 46799588, 46811996, 46816604, 46823660, 46829596, 46842008, 46846144, 46855264, 46861408, 46869684, 46875000, 46886280] 12387 46643018 = some 46886280 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_12451 : CheckedPrefix 12451 47129316 :=
  extend_prefix prefix_through_12419 (show checkRows [46889448, 46901868, 46908078, 46916078, 46922286, 46930686, 46934574, 46945998, 46951710, 46959990, 46964470, 46976470, 46979926, 46992358, 46998574, 47005198, 47011414, 47023850, 47027990, 47038646, 47043606, 47050326, 47056546, 47068426, 47072266, 47081626, 47086918, 47095198, 47101406, 47113586, 47116866, 47129316] 12419 46886280 = some 47129316 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_12483 : CheckedPrefix 12483 47369468 :=
  extend_prefix prefix_through_12451 (show checkRows [47134956, 47142060, 47147796, 47157364, 47161492, 47173948, 47180176, 47188480, 47192704, 47204416, 47208376, 47219596, 47225356, 47231980, 47237920, 47247712, 47251864, 47263960, 47268664, 47276976, 47283208, 47295680, 47298920, 47308880, 47315116, 47323432, 47329288, 47341766, 47344838, 47355530, 47361692, 47369468] 12451 47129316 = some 47369468 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_12515 : CheckedPrefix 12515 47613610 :=
  extend_prefix prefix_through_12483 (show checkRows [47375708, 47384748, 47388908, 47401394, 47406722, 47414642, 47419634, 47432124, 47436276, 47447436, 47453682, 47459058, 47464658, 47477154, 47481318, 47493358, 47498358, 47506674, 47511642, 47524144, 47528304, 47537904, 47543520, 47551080, 47557112, 47567828, 47571140, 47583650, 47589282, 47597346, 47603602, 47613610] 12483 47369468 = some 47613610 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_12547 : CheckedPrefix 12547 47858040 :=
  extend_prefix prefix_through_12515 (show checkRows [47617162, 47629678, 47635358, 47642990, 47647982, 47659826, 47663998, 47674726, 47680726, 47687366, 47693628, 47706154, 47710186, 47720746, 47725018, 47733370, 47739130, 47751430, 47755606, 47765110, 47771374, 47778502, 47784770, 47797308, 47800188, 47812728, 47818998, 47827062, 47832438, 47841654, 47845494, 47858040] 12515 47613610 = some 47858040 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_12579 : CheckedPrefix 12579 48100322 :=
  extend_prefix prefix_through_12547 (show checkRows [47864312, 47872408, 47877408, 47887128, 47891304, 47903856, 47910132, 47916612, 47922660, 47934756, 47937924, 47949804, 47954796, 47962908, 47968608, 47980416, 47984592, 47993184, 47999304, 48007424, 48013704, 48026272, 48029616, 48041208, 48046584, 48054144, 48060430, 48070470, 48074630, 48087206, 48093146, 48100322] 12547 47858040 = some 48100322 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_12611 : CheckedPrefix 12611 48347788 :=
  extend_prefix prefix_through_12579 (show checkRows [48104930, 48116942, 48121118, 48133700, 48138980, 48145684, 48150724, 48162964, 48167156, 48179744, 48184776, 48193164, 48199452, 48210204, 48214400, 48223520, 48229592, 48236504, 48242802, 48255066, 48257946, 48270546, 48276846, 48285246, 48291230, 48301310, 48305110, 48315910, 48322182, 48330570, 48335178, 48347788] 12579 48100322 = some 48347788 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_12643 : CheckedPrefix 12643 48593544 :=
  extend_prefix prefix_through_12611 (show checkRows [48351988, 48364600, 48369592, 48376088, 48381992, 48392792, 48396992, 48409610, 48414650, 48421850, 48428160, 48439800, 48443992, 48453992, 48460140, 48468060, 48472860, 48485244, 48488604, 48500476, 48506788, 48515208, 48521524, 48529732, 48533620, 48546256, 48552416, 48560056, 48565048, 48577688, 48581216, 48593544] 12611 48347788 = some 48593544 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_12675 : CheckedPrefix 12675 48836872 :=
  extend_prefix prefix_through_12643 (show checkRows [48599592, 48606312, 48612634, 48625280, 48629120, 48639056, 48643456, 48651888, 48658212, 48670864, 48674752, 48684872, 48690248, 48698684, 48705012, 48717670, 48721030, 48732530, 48738362, 48745490, 48751818, 48761290, 48765510, 48777886, 48784218, 48792378, 48796698, 48809368, 48813208, 48824296, 48830632, 48836872] 12643 48593544 = some 48836872 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_12707 : CheckedPrefix 12707 49086328 :=
  extend_prefix prefix_through_12675 (show checkRows [48843208, 48854068, 48858292, 48870532, 48875588, 48884036, 48889988, 48901508, 48905108, 48914852, 48921194, 48929650, 48935410, 48948098, 48951410, 48961994, 48967970, 48976430, 48982190, 48992342, 48996390, 49009086, 49014522, 49022394, 49027434, 49039146, 49043178, 49055880, 49062216, 49067496, 49073848, 49086328] 12675 48836872 = some 49086328 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_12739 : CheckedPrefix 12739 49334514 :=
  extend_prefix prefix_through_12707 (show checkRows [49090552, 49103012, 49107812, 49115804, 49121228, 49133940, 49137828, 49147996, 49153436, 49161860, 49168218, 49178514, 49181842, 49194562, 49200922, 49209402, 49215762, 49225922, 49229522, 49240082, 49246130, 49254614, 49259366, 49271630, 49275870, 49286046, 49292412, 49299180, 49305516, 49317936, 49321776, 49334514] 12707 49086328 = some 49334514 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_12771 : CheckedPrefix 12771 49579788 :=
  extend_prefix prefix_through_12739 (show checkRows [49338546, 49346706, 49352778, 49365520, 49369696, 49379888, 49386260, 49393532, 49399904, 49410704, 49413904, 49426304, 49432672, 49440448, 49445908, 49456108, 49460356, 49473112, 49479490, 49487994, 49492474, 49503406, 49507654, 49520416, 49526796, 49533132, 49539012, 49551012, 49554468, 49567124, 49572228, 49579788] 12739 49334514 = some 49579788 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_12803 : CheckedPrefix 12803 49830880 :=
  extend_prefix prefix_through_12771 (show checkRows [49585908, 49598388, 49602644, 49611284, 49617668, 49626184, 49632572, 49644356, 49647716, 49660496, 49665416, 49673936, 49679824, 49690048, 49694308, 49706404, 49712476, 49719532, 49724644, 49737434, 49741274, 49752894, 49759290, 49766106, 49771578, 49784118, 49788330, 49801128, 49806248, 49814248, 49820440, 49830880] 12771 49579788 = some 49830880 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_12835 : CheckedPrefix 12835 50079190 :=
  extend_prefix prefix_through_12803 (show checkRows [49834720, 49844128, 49850176, 49858708, 49865108, 49877916, 49880796, 49893028, 49899432, 49907972, 49914188, 49923468, 49927692, 49938672, 49944048, 49952592, 49957712, 49970532, 49974804, 49987626, 49993098, 49999578, 50005298, 50017898, 50022170, 50034998, 50040126, 50046750, 50053150, 50065630, 50069590, 50079190] 12803 49830880 = some 50079190 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_12867 : CheckedPrefix 12867 50327212 :=
  extend_prefix prefix_through_12835 (show checkRows [50085606, 50093366, 50098826, 50111282, 50114674, 50127514, 50133934, 50142490, 50148106, 50156890, 50161170, 50173546, 50179306, 50187870, 50192990, 50205590, 50209046, 50221898, 50228324, 50235172, 50241596, 50252684, 50256968, 50266928, 50272064, 50280632, 50286896, 50299064, 50303288, 50313128, 50318636, 50327212] 12835 50079190 = some 50327212 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_12899 : CheckedPrefix 12899 50582294 :=
  extend_prefix prefix_through_12867 (show checkRows [50333644, 50345740, 50348620, 50361220, 50367652, 50374996, 50381236, 50391436, 50395468, 50408104, 50414360, 50422784, 50427008, 50438708, 50442740, 50454620, 50461060, 50467924, 50473972, 50484976, 50489248, 50502136, 50507288, 50515880, 50521720, 50534612, 50538284, 50548596, 50554356, 50562948, 50569396, 50582294] 12867 50327212 = some 50582294 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_12931 : CheckedPrefix 12931 50831992 :=
  extend_prefix prefix_through_12899 (show checkRows [50585654, 50596022, 50602472, 50609512, 50615960, 50625816, 50630100, 50643006, 50648526, 50656446, 50661606, 50674516, 50678804, 50691332, 50697192, 50702952, 50709408, 50722324, 50726628, 50739546, 50744154, 50752506, 50757546, 50770468, 50774764, 50783964, 50790124, 50798404, 50804804, 50815880, 50819320, 50831992] 12899 50582294 = some 50831992 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_12963 : CheckedPrefix 12963 51082654 :=
  extend_prefix prefix_through_12931 (show checkRows [50838232, 50846836, 50853052, 50862556, 50865916, 50878076, 50884544, 50892680, 50897848, 50910788, 50915096, 50925932, 50932396, 50939292, 50945764, 50957424, 50961360, 50973724, 50978044, 50986672, 50993144, 51006096, 51010128, 51020488, 51026728, 51034120, 51039520, 51052478, 51055934, 51067886, 51074366, 51082654] 12931 50831992 = some 51082654 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_12995 : CheckedPrefix 12995 51334706 :=
  extend_prefix prefix_through_12963 (show checkRows [51088198, 51098566, 51102886, 51115852, 51122332, 51130132, 51135316, 51145684, 51149732, 51162704, 51168680, 51175560, 51182040, 51194316, 51197988, 51210966, 51215606, 51224258, 51230748, 51243730, 51248050, 51256786, 51263086, 51270862, 51276942, 51289482, 51292938, 51304738, 51310114, 51318514, 51324850, 51334706] 12963 51082654 = some 51334706 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_13027 : CheckedPrefix 13027 51588298 :=
  extend_prefix prefix_through_12995 (show checkRows [51338810, 51351450, 51357786, 51365202, 51370002, 51383002, 51386922, 51399924, 51406424, 51412952, 51418520, 51431526, 51435846, 51448854, 51454054, 51462726, 51469230, 51478590, 51482910, 51492702, 51499206, 51507882, 51514086, 51526782, 51529662, 51542206, 51548318, 51556994, 51562754, 51573154, 51577138, 51588298] 12995 51334706 = some 51588298 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_13059 : CheckedPrefix 13059 51841464 :=
  extend_prefix prefix_through_13027 (show checkRows [51594810, 51603210, 51608418, 51621210, 51625530, 51638562, 51643854, 51650094, 51656610, 51669646, 51673806, 51684942, 51690126, 51697254, 51703774, 51716816, 51721160, 51731592, 51737512, 51746208, 51751776, 51764824, 51768184, 51780784, 51786784, 51794992, 51801352, 51810280, 51814376, 51826236, 51832764, 51841464] 13027 51588298 = some 51841464 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_13091 : CheckedPrefix 13091 52095726 :=
  extend_prefix prefix_through_13059 (show checkRows [51846680, 51859352, 51863072, 51876134, 51882294, 51888630, 51894978, 51907794, 51911754, 51922950, 51928174, 51936886, 51942934, 51955222, 51959578, 51970018, 51975610, 51984322, 51990346, 52001546, 52005002, 52017854, 52024154, 52031546, 52038086, 52048550, 52052906, 52065402, 52071930, 52080654, 52084494, 52095726] 13059 51841464 = some 52095726 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_13123 : CheckedPrefix 13123 52352940 :=
  extend_prefix prefix_through_13091 (show checkRows [52100086, 52113178, 52119724, 52126636, 52133180, 52144400, 52148576, 52161674, 52166874, 52174794, 52181344, 52194446, 52197902, 52208382, 52214934, 52223126, 52229398, 52242506, 52245674, 52256906, 52262826, 52271106, 52277502, 52287582, 52291950, 52304046, 52309662, 52318406, 52323526, 52336646, 52341020, 52352940] 13091 52095726 = some 52352940 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_13155 : CheckedPrefix 13155 52605642 :=
  extend_prefix prefix_through_13123 (show checkRows [52359084, 52365084, 52371646, 52384772, 52389140, 52401560, 52406360, 52415108, 52420652, 52433192, 52437152, 52447232, 52453792, 52462192, 52468760, 52480016, 52483472, 52495824, 52502394, 52510458, 52516698, 52526218, 52529962, 52543108, 52549300, 52558048, 52563288, 52576438, 52580790, 52592058, 52598634, 52605642] 13123 52352940 = some 52605642 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_13187 : CheckedPrefix 13187 52865640 :=
  extend_prefix prefix_through_13155 (show checkRows [52610922, 52623798, 52627830, 52640988, 52645404, 52653884, 52660464, 52673626, 52678010, 52688538, 52694866, 52701346, 52707922, 52720066, 52723570, 52736740, 52743076, 52751856, 52757496, 52767096, 52771416, 52784592, 52790572, 52798932, 52804196, 52815452, 52819508, 52832690, 52839218, 52846226, 52852454, 52865640] 13155 52605642 = some 52865640 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_13219 : CheckedPrefix 13219 53122874 :=
  extend_prefix prefix_through_13187 (show checkRows [52869384, 52881264, 52886536, 52895328, 52901472, 52914420, 52918812, 52926876, 52933472, 52942000, 52948598, 52961534, 52964734, 52977586, 52982866, 52991614, 52998214, 53008150, 53012350, 53025230, 53031278, 53038190, 53043470, 53055470, 53059862, 53072822, 53079428, 53086468, 53092036, 53105252, 53109656, 53122874] 13187 52865640 = some 53122874 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_13251 : CheckedPrefix 13251 53375924 :=
  extend_prefix prefix_through_13219 (show checkRows [53128154, 53136218, 53142218, 53153546, 53157578, 53167698, 53173906, 53182722, 53189334, 53202562, 53205586, 53218586, 53225194, 53233194, 53239290, 53249874, 53254282, 53265082, 53271700, 53280520, 53285800, 53299040, 53303452, 53314972, 53320012, 53327068, 53333476, 53345692, 53349916, 53363164, 53368364, 53375924] 13219 53122874 = some 53375924 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_13283 : CheckedPrefix 13283 53636972 :=
  extend_prefix prefix_through_13251 (show checkRows [53382548, 53395316, 53399640, 53409240, 53415864, 53424684, 53430360, 53443618, 53446690, 53459714, 53465978, 53474818, 53481442, 53490514, 53494474, 53507740, 53514100, 53522944, 53528248, 53540920, 53544664, 53556904, 53563540, 53570500, 53577136, 53588336, 53592760, 53604100, 53609348, 53617700, 53624084, 53636972] 13251 53375924 = some 53636972 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_13315 : CheckedPrefix 13315 53894810 :=
  extend_prefix prefix_through_13283 (show checkRows [53641292, 53651916, 53657100, 53665668, 53671668, 53684724, 53688260, 53701550, 53708194, 53715754, 53721738, 53732370, 53736786, 53750082, 53756562, 53763762, 53768082, 53781054, 53785482, 53798482, 53805130, 53812218, 53818870, 53830270, 53834702, 53848010, 53852850, 53860914, 53867058, 53880370, 53884162, 53894810] 13283 53636972 = some 53894810 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_13347 : CheckedPrefix 13347 54153594 :=
  extend_prefix prefix_through_13315 (show checkRows [53901466, 53909914, 53916572, 53929172, 53932628, 53942948, 53949608, 53958488, 53965148, 53974748, 53979188, 53992514, 53997890, 54006770, 54011810, 54025140, 54029140, 54042208, 54048704, 54054752, 54061416, 54074752, 54078640, 54091978, 54096906, 54105798, 54111510, 54123630, 54128046, 54138030, 54144702, 54153594] 13315 53894810 = some 54153594 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_13379 : CheckedPrefix 13379 54414146 :=
  extend_prefix prefix_through_13347 (show checkRows [54160034, 54171470, 54174990, 54187158, 54193830, 54202730, 54208790, 54219470, 54223214, 54235526, 54242204, 54250844, 54256156, 54269056, 54273216, 54284040, 54290184, 54296664, 54303144, 54316510, 54320958, 54333838, 54338398, 54347310, 54353994, 54367014, 54371466, 54382066, 54387826, 54394882, 54401570, 54414146] 13347 54153594 = some 54414146 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_13411 : CheckedPrefix 13411 54675758 :=
  extend_prefix prefix_through_13379 (show checkRows [54417698, 54431078, 54437768, 54446684, 54452396, 54463100, 54467324, 54479484, 54486176, 54495100, 54499996, 54511468, 54515788, 54528896, 54535376, 54542000, 54548272, 54561668, 54565028, 54578426, 54583706, 54592634, 54599334, 54611694, 54616158, 54625326, 54632028, 54640668, 54647356, 54658796, 54662348, 54675758] 13379 54414146 = some 54675758 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_13443 : CheckedPrefix 13443 54935476 :=
  extend_prefix prefix_through_13411 (show checkRows [54681494, 54689878, 54696214, 54706942, 54710974, 54724390, 54731098, 54738658, 54743458, 54756878, 54761350, 54774310, 54781014, 54788134, 54793846, 54806782, 54811246, 54823630, 54828622, 54836542, 54842878, 54853678, 54858154, 54868898, 54875614, 54884566, 54891284, 54904484, 54907556, 54920996, 54926516, 54935476] 13411 54675758 = some 54935476 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_13475 : CheckedPrefix 13475 55197368 :=
  extend_prefix prefix_through_13443 (show checkRows [54942196, 54952948, 54957376, 54968128, 54974688, 54983652, 54989012, 55002462, 55006638, 55018858, 55024438, 55030774, 55037270, 55050726, 55055210, 55068314, 55073690, 55081370, 55087922, 55101384, 55105224, 55115992, 55122724, 55131568, 55136752, 55150220, 55153804, 55166548, 55173268, 55182232, 55188968, 55197368] 13443 54935476 = some 55197368 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_13507 : CheckedPrefix 13507 55460784 :=
  extend_prefix prefix_through_13475 (show checkRows [55201856, 55215332, 55221756, 55230740, 55236116, 55247636, 55251452, 55264700, 55271440, 55278160, 55284280, 55297766, 55302246, 55313286, 55318326, 55327314, 55334058, 55347318, 55351446, 55362238, 55367998, 55376158, 55382494, 55395992, 55399592, 55412484, 55419036, 55426740, 55433460, 55443828, 55448328, 55460784] 13475 55197368 = some 55460784 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_13539 : CheckedPrefix 13539 55722916 :=
  extend_prefix prefix_through_13507 (show checkRows [55466904, 55475328, 55479936, 55493160, 55497656, 55511168, 55517664, 55524320, 55530800, 55542380, 55546880, 55559160, 55564152, 55573164, 55579924, 55593446, 55597142, 55607942, 55614704, 55623668, 55630004, 55643288, 55646488, 55658080, 55664416, 55672720, 55679320, 55690144, 55694560, 55708096, 55713892, 55722916] 13507 55460784 = some 55722916 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_13571 : CheckedPrefix 13571 55988504 :=
  extend_prefix prefix_through_13539 (show checkRows [55728324, 55740624, 55744944, 55757992, 55764760, 55770808, 55777048, 55788928, 55793440, 55806176, 55811576, 55820608, 55825888, 55839440, 55843940, 55854780, 55861556, 55870592, 55877370, 55888026, 55891610, 55904910, 55911690, 55919850, 55926630, 55937478, 55940934, 55954500, 55961156, 55970200, 55975304, 55988504] 13539 55722916 = some 55988504 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_13603 : CheckedPrefix 13603 56252252 :=
  extend_prefix prefix_through_13571 (show checkRows [55992536, 56004128, 56010288, 56017488, 56024272, 56037848, 56042168, 56055344, 56059952, 56068988, 56075778, 56088290, 56092802, 56101442, 56108234, 56115986, 56122538, 56135894, 56139494, 56153084, 56159876, 56168500, 56174320, 56185192, 56189272, 56202868, 56209132, 56218192, 56223312, 56234400, 56238932, 56252252] 13571 55988504 = some 56252252 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_13635 : CheckedPrefix 13635 56514894 :=
  extend_prefix prefix_through_13603 (show checkRows [56258660, 56265908, 56272710, 56285070, 56288958, 56302098, 56307538, 56315890, 56322450, 56336062, 56340598, 56349910, 56356246, 56364694, 56370874, 56384492, 56388108, 56401420, 56407216, 56415784, 56422024, 56432824, 56437360, 56450986, 56457798, 56464758, 56469910, 56483182, 56487662, 56501294, 56507694, 56514894] 13603 56252252 = some 56514894 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_13667 : CheckedPrefix 13667 56782370 :=
  extend_prefix prefix_through_13635 (show checkRows [56520726, 56533302, 56537846, 56550870, 56555670, 56564762, 56571206, 56582894, 56587430, 56598342, 56605164, 56614260, 56621076, 56634724, 56637604, 56649124, 56655948, 56664588, 56671414, 56682334, 56686878, 56698578, 56705406, 56714142, 56719598, 56732522, 56736482, 56749082, 56754842, 56762122, 56768954, 56782370] 13635 56514894 = some 56782370 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_13699 : CheckedPrefix 13699 57049144 :=
  extend_prefix prefix_through_13667 (show checkRows [56786594, 56800262, 56805726, 56813286, 56820118, 56832438, 56836806, 56847726, 56854014, 56862846, 56868702, 56882380, 56885836, 56899516, 56906356, 56915476, 56921676, 56930124, 56934684, 56948370, 56954866, 56963290, 56968618, 56982308, 56986196, 56999888, 57006528, 57013088, 57019872, 57033568, 57038128, 57049144] 13667 56782370 = some 57049144 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_13731 : CheckedPrefix 13731 57313808 :=
  extend_prefix prefix_through_13699 (show checkRows [57054584, 57063716, 57069476, 57082916, 57087476, 57098436, 57103716, 57112848, 57119360, 57133068, 57136716, 57150426, 57157274, 57165098, 57171954, 57182034, 57186570, 57198330, 57204828, 57213404, 57218108, 57231828, 57236400, 57250122, 57256746, 57263946, 57270808, 57282040, 57285880, 57299608, 57305096, 57313808] 13699 57049144 = some 57313808 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_13763 : CheckedPrefix 13763 57584392 :=
  extend_prefix prefix_through_13731 (show checkRows [57320672, 57333932, 57337820, 57348380, 57354780, 57363420, 57370288, 57382768, 57386416, 57397216, 57404086, 57413230, 57420094, 57431086, 57435454, 57448910, 57454790, 57463954, 57468954, 57482704, 57487264, 57500192, 57506264, 57512504, 57518984, 57532740, 57537324, 57551082, 57556458, 57564738, 57570630, 57584392] 13731 57313808 = some 57584392 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_13795 : CheckedPrefix 13795 57850124 :=
  extend_prefix prefix_through_13763 (show checkRows [57588712, 57599720, 57606602, 57615050, 57621930, 57633690, 57637146, 57650578, 57656818, 57665998, 57672718, 57682798, 57686638, 57699794, 57706600, 57715780, 57720772, 57734552, 57739144, 57749824, 57756712, 57764056, 57770776, 57783736, 57788320, 57802108, 57806812, 57816004, 57822884, 57835604, 57839564, 57850124] 13763 57584392 = some 57850124 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_13827 : CheckedPrefix 13827 58116314 :=
  extend_prefix prefix_through_13795 (show checkRows [57857020, 57864796, 57871694, 57885492, 57889012, 57902404, 57909136, 57918040, 57923416, 57933416, 57937592, 57951398, 57958294, 57967498, 57973018, 57984850, 57989450, 58002518, 58009424, 58016768, 58023008, 58036448, 58040312, 58053056, 58058576, 58067216, 58074126, 58087326, 58091934, 58101294, 58107954, 58116314] 13795 57850124 = some 58116314 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_13859 : CheckedPrefix 13859 58389754 :=
  extend_prefix prefix_through_13827 (show checkRows [58123226, 58137054, 58140734, 58154564, 58159748, 58168484, 58175400, 58186464, 58191072, 58204672, 58210432, 58218328, 58223832, 58237672, 58242280, 58255888, 58262808, 58269528, 58275072, 58288632, 58293240, 58305820, 58311340, 58320088, 58327012, 58338880, 58343496, 58353864, 58360776, 58369656, 58375896, 58389754] 13827 58116314 = some 58389754 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_13891 : CheckedPrefix 13891 58659138 :=
  extend_prefix prefix_through_13859 (show checkRows [58392634, 58406246, 58412910, 58422150, 58429078, 58439750, 58444370, 58456214, 58463146, 58471858, 58477042, 58488562, 58492914, 58506786, 58512726, 58519926, 58526862, 58540738, 58545346, 58559224, 58564760, 58572680, 58578980, 58592862, 58597086, 58608190, 58614950, 58624202, 58629962, 58642058, 58645754, 58659138] 13859 58389754 = some 58659138 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_13923 : CheckedPrefix 13923 58927594 :=
  extend_prefix prefix_through_13891 (show checkRows [58665738, 58674138, 58681084, 58690588, 58695196, 58708012, 58714960, 58723920, 58729440, 58743340, 58747300, 58761202, 58767442, 58774786, 58781314, 58795220, 58799540, 58811456, 58816544, 58825816, 58832440, 58846352, 58850984, 58860664, 58866544, 58875820, 58882778, 58896218, 58899802, 58913722, 58920682, 58927594] 13891 58659138 = some 58927594 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_13955 : CheckedPrefix 13955 59200224 :=
  extend_prefix prefix_through_13923 (show checkRows [58934438, 58945558, 58949758, 58962934, 58969894, 58979178, 58983930, 58997860, 59002396, 59016328, 59023294, 59030718, 59037054, 59047854, 59052254, 59065878, 59070998, 59080286, 59087256, 59100936, 59104872, 59116024, 59122612, 59131908, 59138228, 59150324, 59153924, 59165876, 59172788, 59182088, 59189064, 59200224] 13923 58927594 = some 59200224 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_13987 : CheckedPrefix 13987 59472004 :=
  extend_prefix prefix_through_13955 (show checkRows [59204872, 59217992, 59223968, 59232248, 59237816, 59251148, 59255420, 59269382, 59276362, 59282410, 59289392, 59303358, 59307966, 59321646, 59326686, 59335998, 59341974, 59355702, 59360054, 59370134, 59377118, 59386430, 59393150, 59405126, 59408838, 59420838, 59427828, 59436876, 59443212, 59454396, 59458284, 59472004] 13955 59200224 = some 59472004 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_14019 : CheckedPrefix 14019 59744136 :=
  extend_prefix prefix_through_13987 (show checkRows [59478436, 59487760, 59493352, 59506504, 59510664, 59522652, 59529648, 59537088, 59544084, 59558080, 59562744, 59576742, 59581542, 59590134, 59597134, 59609014, 59613670, 59624870, 59631678, 59639070, 59645598, 59659606, 59663334, 59677344, 59684064, 59693352, 59698392, 59709600, 59714208, 59727988, 59734792, 59744136] 13987 59472004 = some 59744136 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_14051 : CheckedPrefix 14051 60018620 :=
  extend_prefix prefix_through_14019 (show checkRows [59749736, 59761748, 59766068, 59779676, 59786684, 59793084, 59800096, 59812888, 59816872, 59830900, 59836180, 59845528, 59852536, 59866568, 59871244, 59880844, 59887004, 59896360, 59903378, 59917178, 59920634, 59933918, 59939486, 59948486, 59955506, 59966530, 59971210, 59983970, 59990978, 59998970, 60004570, 60018620] 14019 59744136 = some 60018620 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_14083 : CheckedPrefix 14083 60292560 :=
  extend_prefix prefix_through_14051 (show checkRows [60023300, 60035444, 60042470, 60049958, 60055958, 60070014, 60074214, 60087430, 60092614, 60101686, 60108550, 60120310, 60124982, 60135734, 60142214, 60151574, 60158606, 60171386, 60174554, 60188624, 60195656, 60205036, 60211816, 60223056, 60227280, 60239340, 60246378, 60254586, 60259706, 60273786, 60278478, 60292560] 14051 60018620 = some 60292560 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_14115 : CheckedPrefix 14115 60563722 :=
  extend_prefix prefix_through_14083 (show checkRows [60298584, 60306072, 60313114, 60327200, 60331888, 60345712, 60351344, 60358544, 60365024, 60378272, 60382808, 60394080, 60401120, 60410192, 60415808, 60429272, 60432952, 60446756, 60453156, 60462552, 60469272, 60477912, 60482612, 60496718, 60503770, 60513174, 60518422, 60532294, 60536326, 60549146, 60556202, 60563722] 14083 60292560 = some 60563722 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_14147 : CheckedPrefix 14147 60839540 :=
  extend_prefix prefix_through_14115 (show checkRows [60570778, 60584134, 60588454, 60600550, 60606182, 60615578, 60622310, 60635918, 60640158, 60651358, 60657406, 60666238, 60673294, 60687154, 60690898, 60703930, 60710994, 60719058, 60725898, 60736138, 60740458, 60754318, 60761386, 60770806, 60775606, 60789490, 60794202, 60808344, 60814488, 60821528, 60827948, 60839540] 14115 60563722 = some 60839540 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_14179 : CheckedPrefix 14179 61117516 :=
  extend_prefix prefix_through_14147 (show checkRows [60844220, 60858368, 60864008, 60873160, 60879880, 60894032, 60898064, 60908720, 60915796, 60923716, 60930794, 60944952, 60948664, 60960088, 60967000, 60976440, 60983520, 60994848, 60999564, 61013244, 61018524, 61027968, 61033152, 61046904, 61051624, 61065796, 61072492, 61078972, 61086044, 61100220, 61104636, 61117516] 14147 60839540 = some 61117516 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_14211 : CheckedPrefix 14211 61390668 :=
  extend_prefix prefix_through_14179 (show checkRows [61123180, 61132252, 61138324, 61151404, 61156108, 61167452, 61174332, 61183788, 61190880, 61203036, 61206396, 61219948, 61227036, 61235892, 61242792, 61253416, 61257160, 61271356, 61278196, 61287660, 61293260, 61306160, 61310876, 61323044, 61329908, 61337476, 61344578, 61358784, 61363392, 61376496, 61381200, 61390668] 14179 61117516 = some 61390668 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_14243 : CheckedPrefix 14243 61671066 :=
  extend_prefix prefix_through_14211 (show checkRows [61396428, 61410348, 61414836, 61426204, 61433308, 61441420, 61448528, 61462448, 61466192, 61480412, 61486964, 61495564, 61501612, 61512972, 61517712, 61531552, 61538664, 61547304, 61552992, 61564440, 61569176, 61583036, 61589496, 61596408, 61603524, 61617120, 61621152, 61634872, 61640504, 61649704, 61656824, 61671066] 14211 61390668 = some 61671066 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_14275 : CheckedPrefix 14275 61945174 :=
  extend_prefix prefix_through_14243 (show checkRows [61675810, 61684450, 61691138, 61700630, 61707158, 61721406, 61725006, 61739256, 61745352, 61754852, 61761978, 61773378, 61777698, 61791634, 61798762, 61806826, 61812106, 61825258, 61830010, 61843418, 61850546, 61858130, 61864238, 61877198, 61881678, 61895178, 61900882, 61910122, 61917226, 61929454, 61933774, 61945174] 14243 61671066 = some 61945174 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_14307 : CheckedPrefix 14307 62222806 :=
  extend_prefix prefix_through_14275 (show checkRows [61952062, 61961578, 61967958, 61981998, 61985070, 61999350, 62006262, 62015370, 62022510, 62033934, 62038694, 62049926, 62056550, 62065190, 62070902, 62084702, 62089454, 62103746, 62109866, 62117482, 62124626, 62137618, 62142382, 62156422, 62161222, 62169358, 62176508, 62190810, 62195546, 62206986, 62213806, 62222806] 14275 61945174 = some 62222806 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_14339 : CheckedPrefix 14339 62502928 :=
  extend_prefix prefix_through_14307 (show checkRows [62228854, 62242774, 62246518, 62259518, 62266670, 62275454, 62282174, 62291966, 62296734, 62310810, 62317968, 62327040, 62332736, 62347056, 62350656, 62364978, 62372138, 62379738, 62385786, 62400112, 62404864, 62416480, 62422208, 62431168, 62438332, 62451352, 62456128, 62467168, 62473312, 62482708, 62489704, 62502928] 14307 62222806 = some 62502928 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_14371 : CheckedPrefix 14371 62781854 :=
  extend_prefix prefix_through_14339 (show checkRows [62506736, 62521076, 62528076, 62536260, 62542740, 62553540, 62558316, 62572662, 62579382, 62588946, 62593746, 62607858, 62612082, 62625942, 62633118, 62639838, 62646750, 62659014, 62663798, 62677902, 62683630, 62693202, 62700174, 62714214, 62718102, 62728086, 62734606, 62744182, 62751350, 62765718, 62769542, 62781854] 14339 62502928 = some 62781854 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_14403 : CheckedPrefix 14403 63060694 :=
  extend_prefix prefix_through_14371 (show checkRows [62789038, 62798614, 62805800, 62816800, 62821584, 62834644, 62840260, 62849844, 62855588, 62869700, 62874116, 62887724, 62894444, 62900972, 62908164, 62922550, 62926870, 62941258, 62947010, 62955650, 62961794, 62975762, 62980558, 62992070, 62999030, 63008626, 63015490, 63026050, 63029890, 63044290, 63051094, 63060694] 14371 62781854 = some 63060694 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_14435 : CheckedPrefix 14435 63342176 :=
  extend_prefix prefix_through_14403 (show checkRows [63067318, 63078406, 63082522, 63096928, 63104128, 63113728, 63118928, 63133338, 63138138, 63149898, 63157104, 63164544, 63171200, 63184496, 63189248, 63203666, 63208562, 63216482, 63223692, 63238114, 63242914, 63254434, 63261646, 63269854, 63277066, 63291142, 63294598, 63309028, 63315428, 63324452, 63330632, 63342176] 14403 63060694 = some 63342176 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_14467 : CheckedPrefix 14467 63623800 :=
  extend_prefix prefix_through_14435 (show checkRows [63346976, 63361412, 63368630, 63378254, 63383726, 63396098, 63400690, 63412690, 63419554, 63427186, 63434146, 63448592, 63452624, 63467072, 63472512, 63482144, 63489368, 63503576, 63507896, 63517640, 63524264, 63533624, 63540852, 63554532, 63558372, 63572832, 63579024, 63588660, 63595828, 63606308, 63611128, 63623800] 14435 63342176 = some 63623800 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_14499 : CheckedPrefix 14499 63903534 :=
  extend_prefix prefix_through_14467 (show checkRows [63631032, 63638520, 63644304, 63658248, 63663000, 63677080, 63684316, 63691996, 63697516, 63711496, 63716032, 63730510, 63736270, 63745918, 63752590, 63764998, 63769478, 63781062, 63788304, 63797064, 63804304, 63818792, 63821960, 63836072, 63843316, 63852976, 63860222, 63870878, 63875678, 63887342, 63893922, 63903534] 14467 63623800 = some 63903534 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_14531 : CheckedPrefix 14531 64188194 :=
  extend_prefix prefix_through_14499 (show checkRows [63909134, 63922766, 63927598, 63942100, 63948148, 63955876, 63963128, 63977384, 63981704, 63994884, 64000684, 64008964, 64016212, 64030072, 64034712, 64046320, 64053160, 64062832, 64068592, 64083110, 64086630, 64100022, 64107094, 64116478, 64123738, 64133578, 64138402, 64152658, 64159890, 64169186, 64174994, 64188194] 14499 63903534 = some 64188194 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_14563 : CheckedPrefix 14563 64473192 :=
  extend_prefix prefix_through_14531 (show checkRows [64192322, 64206854, 64213406, 64220318, 64227182, 64241718, 64246562, 64258442, 64264250, 64273610, 64280210, 64294752, 64299552, 64311184, 64317412, 64326340, 64333612, 64348160, 64352000, 64366550, 64373334, 64380894, 64387770, 64398970, 64403818, 64418374, 64425374, 64434614, 64439222, 64453782, 64458630, 64473192] 14531 64188194 = some 64473192 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_14595 : CheckedPrefix 14595 64752876 :=
  extend_prefix prefix_through_14563 (show checkRows [64479792, 64487552, 64494834, 64507314, 64512162, 64525858, 64531378, 64541086, 64548370, 64560898, 64565050, 64575450, 64582730, 64592138, 64599194, 64613474, 64617362, 64629854, 64636806, 64646526, 64653814, 64665478, 64669318, 64683374, 64689614, 64699334, 64705166, 64719756, 64724364, 64738956, 64746252, 64752876] 14563 64473192 = some 64752876 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_14627 : CheckedPrefix 14627 65039248 :=
  extend_prefix prefix_through_14595 (show checkRows [64759916, 64773176, 64778036, 64791500, 64797260, 64806620, 64812836, 64826564, 64831428, 64842516, 64849644, 64859364, 64865924, 64878440, 64882328, 64896152, 64902872, 64912612, 64919918, 64931150, 64935182, 64949442, 64956750, 64965590, 64970966, 64985586, 64990458, 65002986, 65010282, 65017482, 65024622, 65039248] 14595 64752876 = some 65039248 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_14659 : CheckedPrefix 14659 65325696 :=
  extend_prefix prefix_through_14627 (show checkRows [65043824, 65058452, 65062772, 65072524, 65079484, 65094116, 65098976, 65110680, 65117996, 65125676, 65132420, 65147058, 65150898, 65164208, 65171528, 65181284, 65187548, 65198748, 65203628, 65218028, 65225348, 65234564, 65240404, 65251492, 65255812, 65270464, 65277344, 65285152, 65292448, 65307104, 65311280, 65325696] 14627 65039248 = some 65325696 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_14691 : CheckedPrefix 14691 65607636 :=
  extend_prefix prefix_through_14659 (show checkRows [65331552, 65341272, 65348602, 65361202, 65365618, 65375650, 65382982, 65392758, 65399670, 65414338, 65418226, 65432018, 65438258, 65447762, 65453922, 65465642, 65470530, 65484066, 65491186, 65499538, 65505394, 65519746, 65524638, 65539320, 65546660, 65553700, 65559988, 65573884, 65578492, 65592748, 65598124, 65607636] 14659 65325696 = some 65607636 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_14723 : CheckedPrefix 14723 65897042 :=
  extend_prefix prefix_through_14691 (show checkRows [65614980, 65627568, 65632248, 65644000, 65650640, 65659880, 65667228, 65681926, 65685286, 65699686, 65707036, 65715772, 65723116, 65734124, 65738660, 65750060, 65757412, 65767216, 65773096, 65787448, 65792344, 65807056, 65813356, 65821132, 65827900, 65842616, 65847056, 65861376, 65867008, 65875408, 65882320, 65897042] 14691 65607636 = some 65897042 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_14755 : CheckedPrefix 14755 66181754 :=
  extend_prefix prefix_through_14723 (show checkRows [65901938, 65912738, 65919866, 65929682, 65935970, 65948210, 65952130, 65966860, 65973916, 65983732, 65990908, 66000988, 66005884, 66020620, 66027988, 66037236, 66042516, 66057256, 66061144, 66075224, 66082136, 66089992, 66097192, 66111938, 66116850, 66129198, 66134998, 66143878, 66151238, 66165990, 66170906, 66181754] 14723 65897042 = some 66181754 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_14787 : CheckedPrefix 14787 66468056 :=
  extend_prefix prefix_through_14755 (show checkRows [66187514, 66197350, 66204526, 66219284, 66223124, 66237348, 66243948, 66251724, 66259104, 66270912, 66275576, 66290342, 66297062, 66306890, 66311930, 66326700, 66331620, 66344100, 66351316, 66359156, 66366540, 66379200, 66384120, 66398898, 66404802, 66413874, 66420858, 66435640, 66439480, 66451304, 66458696, 66468056] 14755 66181754 = some 66468056 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_14819 : CheckedPrefix 14819 66757124 :=
  extend_prefix prefix_through_14787 (show checkRows [66475448, 66489572, 66493156, 66505828, 66513052, 66522912, 66529728, 66540448, 66545344, 66560140, 66566440, 66576304, 66582064, 66595744, 66600676, 66615236, 66622636, 66629260, 66635980, 66648652, 66653580, 66668080, 66674000, 66683872, 66689944, 66704756, 66709688, 66721536, 66728928, 66737888, 66745028, 66757124] 14787 66468056 = some 66757124 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_14851 : CheckedPrefix 14851 67046686 :=
  extend_prefix prefix_through_14819 (show checkRows [66760580, 66775400, 66782810, 66792530, 66799442, 66811282, 66815506, 66830332, 66837052, 66846936, 66852864, 66867694, 66872590, 66884254, 66891670, 66899062, 66906478, 66920878, 66925822, 66938422, 66943414, 66952630, 66959830, 66974672, 66979616, 66991488, 66998328, 67006728, 67013896, 67028236, 67031836, 67046686] 14819 66757124 = some 67046686 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_14883 : CheckedPrefix 14883 67333562 :=
  extend_prefix prefix_through_14851 (show checkRows [67053862, 67063762, 67070122, 67082002, 67086946, 67101542, 67107878, 67116950, 67122886, 67134406, 67139358, 67153966, 67161390, 67169310, 67176742, 67191608, 67195784, 67210652, 67216596, 67226508, 67232748, 67247376, 67252128, 67261728, 67269164, 67278236, 67285460, 67300338, 67304178, 67318390, 67324762, 67333562] 14851 67046686 = some 67333562 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_14915 : CheckedPrefix 14915 67624896 :=
  extend_prefix prefix_through_14883 (show checkRows [67340882, 67351826, 67356782, 67371668, 67379108, 67387604, 67393556, 67408446, 67413054, 67427614, 67434374, 67442294, 67448342, 67463238, 67467798, 67482334, 67488254, 67498186, 67505636, 67518404, 67523156, 67533956, 67541124, 67551060, 67558512, 67572528, 67575888, 67588848, 67596272, 67606208, 67613664, 67624896] 14883 67333562 = some 67624896 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_14947 : CheckedPrefix 14947 67915644 :=
  extend_prefix prefix_through_14915 (show checkRows [67629376, 67642156, 67649614, 67659558, 67665510, 67680042, 67685010, 67699932, 67705692, 67713612, 67720620, 67733380, 67738340, 67753268, 67759236, 67767660, 67775124, 67789812, 67794492, 67805916, 67813380, 67822548, 67828308, 67843246, 67847182, 67861834, 67869034, 67878378, 67885834, 67895914, 67900698, 67915644] 14915 67624896 = some 67915644 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_14979 : CheckedPrefix 14979 68205696 :=
  extend_prefix prefix_through_14947 (show checkRows [67922844, 67931844, 67937124, 67952074, 67956298, 67970446, 67977922, 67985890, 67993366, 68008322, 68013290, 68026106, 68031226, 68041198, 68048678, 68062478, 68067182, 68078702, 68085110, 68095082, 68102562, 68117530, 68121514, 68135114, 68142170, 68150090, 68157576, 68169536, 68174144, 68188224, 68195712, 68205696] 14947 67915644 = some 68205696 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_15011 : CheckedPrefix 15011 68498160 :=
  extend_prefix prefix_through_14979 (show checkRows [68210784, 68225484, 68230004, 68244986, 68252474, 68260250, 68267558, 68280398, 68285390, 68299214, 68305206, 68314638, 68322126, 68335006, 68339038, 68351030, 68358158, 68368154, 68375652, 68390316, 68394316, 68407168, 68414080, 68424076, 68430676, 68442676, 68447476, 68462092, 68468428, 68478432, 68484048, 68498160] 14979 68205696 = some 68498160 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_15043 : CheckedPrefix 15043 68790628 :=
  extend_prefix prefix_through_15011 (show checkRows [68503128, 68518140, 68525646, 68531406, 68538910, 68553926, 68558930, 68573274, 68579274, 68589282, 68595330, 68610090, 68615082, 68627082, 68633902, 68643918, 68650446, 68662542, 68666526, 68681556, 68689068, 68699088, 68706604, 68718124, 68722396, 68736056, 68743400, 68753408, 68759296, 68773024, 68777776, 68790628] 15011 68498160 = some 68790628 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_15075 : CheckedPrefix 15075 69080754 :=
  extend_prefix prefix_through_15043 (show checkRows [68798148, 68805572, 68813094, 68827734, 68832054, 68846854, 68851894, 68861526, 68868806, 68883858, 68888466, 68900506, 68908026, 68916594, 68924122, 68937442, 68941442, 68956502, 68963574, 68973614, 68980046, 68991486, 68996346, 69009306, 69016838, 69026882, 69032322, 69045234, 69050226, 69065298, 69072834, 69080754] 15043 68790628 = some 69080754 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_15107 : CheckedPrefix 15107 69377830 :=
  extend_prefix prefix_through_15075 (show checkRows [69088290, 69103366, 69107662, 69121838, 69127214, 69136334, 69143874, 69158956, 69163972, 69174292, 69181420, 69191172, 69198212, 69213032, 69217048, 69232138, 69238018, 69247090, 69254636, 69266708, 69271316, 69285896, 69293444, 69302060, 69308060, 69323160, 69328188, 69341908, 69349332, 69356820, 69362724, 69377830] 15075 69080754 = some 69377830 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_15139 : CheckedPrefix 15139 69673700 :=
  extend_prefix prefix_through_15107 (show checkRows [69382862, 69397422, 69403462, 69412966, 69420518, 69432614, 69437174, 69449262, 69456818, 69466894, 69474452, 69488396, 69491852, 69506972, 69514532, 69524472, 69531600, 69542600, 69547640, 69560600, 69567800, 69577640, 69583272, 69598402, 69603010, 69617698, 69623770, 69631834, 69638554, 69653690, 69658562, 69673700] 15107 69377830 = some 69673700 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_15171 : CheckedPrefix 15171 69963394 :=
  extend_prefix prefix_through_15139 (show checkRows [69679748, 69688316, 69695708, 69710036, 69715076, 69726212, 69733784, 69742424, 69748904, 69764052, 69768052, 69782956, 69790524, 69800624, 69808200, 69818568, 69823608, 69838084, 69844324, 69854044, 69860092, 69875252, 69879356, 69894204, 69901308, 69909372, 69916954, 69931570, 69936562, 69948322, 69954082, 69963394] 15139 69673700 = some 69963394 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_15203 : CheckedPrefix 15203 70263060 :=
  extend_prefix prefix_through_15171 (show checkRows [69970978, 69986150, 69991190, 70003310, 70009790, 70019906, 70027494, 70042278, 70045798, 70059046, 70066636, 70075276, 70082188, 70094332, 70099392, 70114578, 70122170, 70132010, 70137050, 70150850, 70155890, 70171082, 70178502, 70186598, 70193878, 70205830, 70210566, 70225764, 70231524, 70241640, 70248540, 70263060] 15171 69963394 = some 70263060 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_15235 : CheckedPrefix 15235 70557222 :=
  extend_prefix prefix_through_15203 (show checkRows [70267380, 70279540, 70287142, 70296934, 70304534, 70319450, 70323194, 70335674, 70343278, 70352478, 70360084, 70371476, 70376532, 70391748, 70398264, 70407768, 70413848, 70428548, 70433420, 70447460, 70454340, 70461060, 70468320, 70483546, 70488514, 70503490, 70509578, 70519730, 70525874, 70541106, 70546182, 70557222] 15203 70263060 = some 70557222 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_15267 : CheckedPrefix 15267 70851666 :=
  extend_prefix prefix_through_15235 (show checkRows [70564230, 70574382, 70581582, 70594602, 70598634, 70613874, 70621494, 70631654, 70638998, 70651190, 70655150, 70670126, 70677742, 70686190, 70692190, 70707190, 70711990, 70725058, 70732394, 70740458, 70748082, 70761042, 70766126, 70781384, 70786568, 70796740, 70803772, 70819034, 70824026, 70835786, 70842954, 70851666] 15235 70557222 = some 70851666 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_15299 : CheckedPrefix 15299 71153812 :=
  extend_prefix prefix_through_15267 (show checkRows [70858586, 70873854, 70877918, 70893188, 70900404, 70910580, 70917120, 70928160, 70932912, 70948188, 70955826, 70965066, 70971146, 70983674, 70988750, 71002190, 71009830, 71017974, 71025616, 71040902, 71044934, 71060222, 71065742, 71075930, 71083574, 71098454, 71103550, 71113054, 71120670, 71130866, 71138514, 71153812] 15267 70851666 = some 71153812 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_15331 : CheckedPrefix 15331 71451486 :=
  extend_prefix prefix_through_15299 (show checkRows [71157652, 71170372, 71176924, 71187124, 71194772, 71207012, 71212112, 71227418, 71234810, 71243558, 71249678, 71264678, 71269158, 71284470, 71290950, 71299110, 71305662, 71319806, 71324558, 71339876, 71345988, 71356200, 71363652, 71375532, 71380636, 71392876, 71400364, 71409724, 71417372, 71432700, 71436156, 71451486] 15299 71153812 = some 71451486 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_15363 : CheckedPrefix 15363 71749304 :=
  extend_prefix prefix_through_15331 (show checkRows [71459150, 71468798, 71475198, 71487462, 71492502, 71505606, 71513274, 71523498, 71529066, 71543234, 71548346, 71563394, 71569922, 71577122, 71584794, 71599890, 71605002, 71620350, 71626470, 71634534, 71641734, 71655894, 71661006, 71672814, 71679774, 71690010, 71696586, 71711944, 71716040, 71731400, 71739080, 71749304] 15331 71451486 = some 71749304 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_15395 : CheckedPrefix 15395 72047016 :=
  extend_prefix prefix_through_15363 (show checkRows [71756608, 71767120, 71771824, 71785684, 71792852, 71802788, 71808612, 71823156, 71827476, 71842848, 71850534, 71858534, 71865974, 71881350, 71885990, 71898158, 71904302, 71914550, 71922240, 71937622, 71942742, 71954262, 71960814, 71970582, 71978274, 71992254, 71996142, 72011532, 72018444, 72027228, 72034704, 72047016] 15363 71749304 = some 72047016 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_15427 : CheckedPrefix 15427 72349038 :=
  extend_prefix prefix_through_15395 (show checkRows [72052144, 72067280, 72074978, 72084722, 72089522, 72104922, 72109722, 72124842, 72132542, 72140030, 72147732, 72160332, 72165420, 72180000, 72185808, 72195128, 72202832, 72218244, 72222636, 72234964, 72242324, 72252584, 72259688, 72274184, 72278280, 72291492, 72298492, 72308476, 72316156, 72328476, 72333612, 72349038] 15395 72047016 = some 72349038 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_15459 : CheckedPrefix 15459 72646004 :=
  extend_prefix prefix_through_15427 (show checkRows [72355086, 72365022, 72371190, 72385422, 72390558, 72403758, 72411474, 72418530, 72425762, 72440798, 72445718, 72461156, 72467300, 72477592, 72484204, 72499646, 72503966, 72516318, 72524040, 72533760, 72541480, 72554716, 72558796, 72574246, 72581970, 72591570, 72599296, 72610496, 72614720, 72628160, 72635700, 72646004] 15427 72349038 = some 72646004 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_15491 : CheckedPrefix 15491 72948138 :=
  extend_prefix prefix_through_15459 (show checkRows [72652180, 72667640, 72672788, 72685760, 72693488, 72701728, 72708208, 72723674, 72728826, 72743766, 72748374, 72758634, 72766362, 72781834, 72786990, 72799350, 72806838, 72814758, 72822318, 72837102, 72841134, 72856366, 72864106, 72873610, 72880162, 72891826, 72896754, 72911314, 72918354, 72928674, 72934866, 72948138] 15459 72646004 = some 72948138 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_15523 : CheckedPrefix 15523 73250866 :=
  extend_prefix prefix_through_15491 (show checkRows [72953298, 72968790, 72976350, 72984606, 72991710, 73007206, 73011526, 73025606, 73031606, 73041938, 73049330, 73064378, 73068986, 73079594, 73087346, 73097678, 73105430, 73119734, 73123414, 73138924, 73145548, 73155888, 73163644, 73175516, 73180676, 73195872, 73203630, 73212486, 73218630, 73231750, 73236502, 73250866] 15491 72948138 = some 73250866 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_15555 : CheckedPrefix 15555 73549562 :=
  extend_prefix prefix_through_15523 (show checkRows [73258626, 73266546, 73273194, 73288720, 73293888, 73309072, 73315280, 73325240, 73332280, 73345552, 73350724, 73362148, 73369908, 73380264, 73387560, 73402680, 73406136, 73421676, 73429020, 73438380, 73445772, 73458204, 73463384, 73476704, 73483568, 73493648, 73499848, 73515398, 73520582, 73535882, 73541882, 73549562] 15523 73250866 = some 73549562 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_15587 : CheckedPrefix 15587 73856662 :=
  extend_prefix prefix_through_15555 (show checkRows [73557338, 73572518, 73577702, 73593260, 73599468, 73607244, 73614744, 73630032, 73635216, 73646496, 73654056, 73664432, 73671056, 73686624, 73690752, 73705624, 73712920, 73722888, 73730064, 73740624, 73745264, 73760384, 73768172, 73778540, 73784300, 73799880, 73804248, 73819830, 73827606, 73835910, 73843702, 73856662] 15555 73549562 = some 73856662 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_15619 : CheckedPrefix 15619 74160490 :=
  extend_prefix prefix_through_15587 (show checkRows [73861846, 73874326, 73880558, 73890950, 73898742, 73913802, 73918730, 73931202, 73937874, 73948266, 73955346, 73970106, 73973946, 73989546, 73997050, 74005954, 74013498, 74025978, 74030874, 74046480, 74054280, 74063520, 74068848, 74084160, 74089360, 74103760, 74111320, 74119624, 74127304, 74139976, 74144872, 74160490] 15587 73856662 = some 74160490 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_15651 : CheckedPrefix 15651 74463636 :=
  extend_prefix prefix_through_15619 (show checkRows [74166090, 74176170, 74183802, 74198490, 74202810, 74215310, 74222510, 74232926, 74240738, 74256366, 74260526, 74272286, 74280094, 74290462, 74298278, 74310342, 74315550, 74330346, 74337042, 74346642, 74352274, 74367914, 74372594, 74388236, 74396056, 74403160, 74410982, 74426628, 74431812, 74447460, 74453700, 74463636] 15619 74160490 = some 74463636 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_15683 : CheckedPrefix 15683 74771812 :=
  extend_prefix prefix_through_15651 (show checkRows [74469684, 74483904, 74489120, 74501120, 74508464, 74518256, 74526084, 74539500, 74543532, 74559192, 74566792, 74576736, 74583776, 74595296, 74599760, 74615426, 74623258, 74633698, 74639962, 74655632, 74660848, 74674276, 74681636, 74688836, 74696672, 74712032, 74716784, 74732462, 74737838, 74748290, 74756130, 74771812] 15651 74463636 = some 74771812 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_15715 : CheckedPrefix 15715 75072772 :=
  extend_prefix prefix_through_15683 (show checkRows [74777036, 74789580, 74796180, 74805036, 74812524, 74827644, 74831820, 74845260, 74853104, 74863564, 74869828, 74881924, 74887108, 74901368, 74909004, 74919468, 74925708, 74939160, 74944392, 74959672, 74966872, 74975224, 74983076, 74998532, 75002372, 75017376, 75023656, 75034128, 75041968, 75056836, 75062020, 75072772] 15683 74771812 = some 75072772 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_15747 : CheckedPrefix 15747 75377364 :=
  extend_prefix prefix_through_15715 (show checkRows [75080628, 75089988, 75097548, 75111828, 75115988, 75131432, 75138164, 75148640, 75156500, 75168020, 75173260, 75188986, 75196842, 75205746, 75211026, 75226756, 75231508, 75247240, 75255106, 75263490, 75270210, 75285946, 75290986, 75306724, 75313012, 75322372, 75329764, 75342148, 75347268, 75359412, 75367284, 75377364] 15715 75072772 = some 75377364 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_15779 : CheckedPrefix 15779 75687538 :=
  extend_prefix prefix_through_15747 (show checkRows [75384924, 75400672, 75404272, 75419176, 75426296, 75436504, 75444380, 75456348, 75461148, 75474648, 75482526, 75492318, 75498590, 75514350, 75519390, 75533710, 75540454, 75548854, 75556736, 75572502, 75577686, 75592230, 75598134, 75607134, 75615018, 75630790, 75635550, 75648150, 75655318, 75665830, 75672298, 75687538] 15747 75377364 = some 75687538 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_15811 : CheckedPrefix 15811 75995036 :=
  extend_prefix prefix_through_15779 (show checkRows [75691730, 75707102, 75714374, 75724894, 75732782, 75742382, 75747638, 75763424, 75771316, 75781252, 75787564, 75803354, 75807770, 75822618, 75830314, 75838090, 75845250, 75861046, 75866310, 75879270, 75885510, 75895542, 75903442, 75919244, 75924500, 75936596, 75943364, 75952924, 75959836, 75975644, 75979484, 75995036] 15779 75687538 = some 75995036 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_15843 : CheckedPrefix 15843 76301094 :=
  extend_prefix prefix_through_15811 (show checkRows [76002692, 76011692, 76019598, 76032246, 76037510, 76053326, 76060506, 76071050, 76076426, 76091018, 76096274, 76112096, 76119488, 76127888, 76135568, 76147664, 76152936, 76167316, 76173644, 76184192, 76192104, 76207644, 76211676, 76224340, 76231972, 76242528, 76250446, 76265902, 76269742, 76282702, 76290534, 76301094] 15811 75995036 = some 76301094 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_15875 : CheckedPrefix 15875 76608774 :=
  extend_prefix prefix_through_15843 (show checkRows [76308518, 76321190, 76326158, 76339886, 76346654, 76357202, 76363522, 76377822, 76383102, 76398682, 76406608, 76413808, 76421728, 76437328, 76442608, 76458466, 76464226, 76474146, 76480266, 76495554, 76500834, 76512786, 76520718, 76530798, 76538730, 76552326, 76556374, 76571918, 76579598, 76588238, 76596174, 76608774] 15843 76301094 = some 76608774 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_15907 : CheckedPrefix 15907 76920060 :=
  extend_prefix prefix_through_15875 (show checkRows [76613310, 76629186, 76636642, 76646938, 76653274, 76669154, 76674446, 76688054, 76694894, 76703342, 76710518, 76726404, 76731684, 76747572, 76752996, 76763588, 76771204, 76786384, 76791676, 76802556, 76810500, 76819572, 76827520, 76842184, 76846344, 76862244, 76870194, 76879914, 76886634, 76899354, 76904154, 76920060] 15875 76608774 = some 76920060 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_15939 : CheckedPrefix 15939 77227114 :=
  extend_prefix prefix_through_15907 (show checkRows [76927740, 76938344, 76944392, 76958024, 76962632, 76978544, 76986320, 76994800, 77002368, 77016828, 77021364, 77037282, 77043618, 77053698, 77061222, 77077144, 77082448, 77092528, 77100490, 77111106, 77118306, 77133282, 77137458, 77153122, 77159938, 77170242, 77177922, 77190666, 77195914, 77211850, 77219194, 77227114] 15907 76920060 = some 77227114 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_15971 : CheckedPrefix 15971 77540626 :=
  extend_prefix prefix_through_15939 (show checkRows [77233482, 77248566, 77253878, 77269566, 77277534, 77286030, 77292366, 77307846, 77313150, 77328670, 77334270, 77344062, 77352030, 77365134, 77370450, 77383210, 77391186, 77401770, 77409570, 77425528, 77428984, 77443484, 77451096, 77461080, 77468424, 77480664, 77485980, 77499660, 77507628, 77518272, 77524656, 77540626] 15939 77227114 = some 77540626 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_16003 : CheckedPrefix 16003 77851644 :=
  extend_prefix prefix_through_15971 (show checkRows [77545466, 77561438, 77568242, 77576642, 77584626, 77599362, 77604686, 77619302, 77625190, 77634310, 77642110, 77656630, 77661814, 77673958, 77681950, 77692462, 77699302, 77714962, 77718802, 77734792, 77742784, 77753440, 77760700, 77771644, 77776684, 77791724, 77799284, 77809948, 77816348, 77832348, 77836884, 77851644] 15971 77540626 = some 77851644 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_16035 : CheckedPrefix 16035 78160000 :=
  extend_prefix prefix_through_16003 (show checkRows [77859644, 77867324, 77875124, 77891130, 77896058, 77909774, 77916174, 77926830, 77934834, 77950542, 77955534, 77968342, 77974102, 77984182, 77992190, 78007934, 78012158, 78027710, 78035720, 78044792, 78052800, 78065600, 78070940, 78084740, 78092752, 78102544, 78108016, 78122096, 78127408, 78143440, 78151456, 78160000] 16003 77851644 = some 78160000 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_16067 : CheckedPrefix 16067 78475088 :=
  extend_prefix prefix_through_16035 (show checkRows [78167560, 78180664, 78185524, 78201148, 78207548, 78218240, 78225632, 78241352, 78245912, 78258744, 78266584, 78277276, 78284700, 78299280, 78303520, 78317272, 78325296, 78335996, 78343652, 78354884, 78360212, 78376268, 78382748, 78393148, 78398908, 78414968, 78420320, 78436382, 78444382, 78451294, 78459022, 78475088] 16035 78160000 = some 78475088 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_16099 : CheckedPrefix 16099 78789118 :=
  extend_prefix prefix_through_16067 (show checkRows [78479984, 78496052, 78502476, 78512196, 78518916, 78534988, 78539956, 78552796, 78560832, 78571040, 78579078, 78592854, 78597078, 78611910, 78618630, 78629346, 78637386, 78650250, 78654834, 78670920, 78678960, 78689280, 78695712, 78711802, 78717130, 78729010, 78736426, 78744490, 78752522, 78768618, 78773982, 78789118] 16067 78475088 = some 78789118 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_16131 : CheckedPrefix 16131 79100328 :=
  extend_prefix prefix_through_16099 (show checkRows [78794398, 78805126, 78812998, 78829100, 78833900, 78846780, 78854832, 78863184, 78871236, 78887076, 78891348, 78907458, 78914946, 78925346, 78932246, 78943926, 78948918, 78964738, 78972796, 78983488, 78989248, 79002772, 79008144, 79023544, 79031272, 79039672, 79046992, 79063118, 79067726, 79083728, 79090176, 79100328] 16099 78789118 = some 79100328 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_16163 : CheckedPrefix 16163 79416010 :=
  extend_prefix prefix_through_16131 (show checkRows [79108104, 79121928, 79127304, 79138344, 79146408, 79156128, 79164196, 79180334, 79184622, 79200762, 79207674, 79218434, 79226498, 79239410, 79244162, 79260002, 79267322, 79276538, 79282298, 79297898, 79303274, 79318842, 79326682, 79335274, 79342186, 79358086, 79363470, 79376910, 79383310, 79394082, 79402162, 79416010] 16131 79100328 = some 79416010 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_16195 : CheckedPrefix 16195 79729528 :=
  extend_prefix prefix_through_16163 (show checkRows [79421386, 79433866, 79441754, 79451866, 79459594, 79473850, 79477210, 79493122, 79500562, 79511326, 79519412, 79532332, 79537708, 79551568, 79559656, 79570440, 79576904, 79591604, 79596644, 79612826, 79619354, 79627226, 79635318, 79651504, 79656544, 79672732, 79679204, 79688420, 79695460, 79711652, 79717048, 79729528] 16163 79416010 = some 79729528 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_16227 : CheckedPrefix 16227 80041632 :=
  extend_prefix prefix_through_16195 (show checkRows [79737624, 79748420, 79754756, 79770692, 79775012, 79790244, 79798344, 79808144, 79816244, 79827332, 79832516, 79847852, 79855948, 79866748, 79873228, 79887340, 79891948, 79907608, 79914868, 79922964, 79931068, 79947284, 79952276, 79966136, 79972616, 79983428, 79991538, 80007760, 80012752, 80024352, 80030832, 80041632] 16195 79729528 = some 80041632 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_16259 : CheckedPrefix 16259 80363920 :=
  extend_prefix prefix_through_16227 (show checkRows [80049744, 80065972, 80070292, 80086522, 80094634, 80103898, 80112014, 80124174, 80128974, 80143950, 80151694, 80162518, 80167894, 80183878, 80189290, 80205058, 80212858, 80221066, 80229188, 80241788, 80247196, 80263444, 80269444, 80280276, 80287892, 80304144, 80308680, 80321680, 80329744, 80340580, 80347960, 80363920] 16227 80041632 = some 80363920 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_16291 : CheckedPrefix 16291 80676650 :=
  extend_prefix prefix_through_16259 (show checkRows [80368240, 80381440, 80389352, 80399288, 80406920, 80419928, 80425348, 80441614, 80448502, 80457462, 80463966, 80479878, 80485254, 80501526, 80509482, 80516682, 80524170, 80540010, 80545434, 80561418, 80567178, 80577870, 80584842, 80600250, 80605354, 80618378, 80626026, 80636586, 80644714, 80657530, 80661850, 80676650] 16259 80363920 = some 80676650 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_16323 : CheckedPrefix 16323 80994650 :=
  extend_prefix prefix_through_16291 (show checkRows [80684794, 80695654, 80703800, 80716832, 80721440, 80737316, 80745156, 80756016, 80762496, 80778796, 80783116, 80796172, 80804316, 80813004, 80820864, 80836440, 80841840, 80857756, 80863324, 80874196, 80882348, 80897168, 80902604, 80914604, 80922760, 80931832, 80939752, 80956070, 80960166, 80975610, 80983770, 80994650] 16291 80676650 = some 80994650 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_16355 : CheckedPrefix 16355 81312560 :=
  extend_prefix prefix_through_16323 (show checkRows [81000890, 81013930, 81019366, 81035102, 81042590, 81053474, 81059634, 81073626, 81079066, 81095398, 81103564, 81111484, 81119644, 81134524, 81139180, 81155518, 81161566, 81171598, 81179768, 81195776, 81201200, 81212384, 81219804, 81230700, 81238620, 81254968, 81259288, 81275360, 81282272, 81292568, 81299480, 81312560] 16323 80994650 = some 81312560 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_16387 : CheckedPrefix 16387 81631382 :=
  extend_prefix prefix_through_16355 (show checkRows [81317712, 81332572, 81340750, 81349390, 81355918, 81372278, 81377678, 81394040, 81402220, 81410940, 81417912, 81433008, 81437808, 81454176, 81460720, 81470896, 81479080, 81493108, 81498564, 81511564, 81519308, 81529916, 81537656, 81552536, 81555992, 81572372, 81580562, 81591146, 81599338, 81611882, 81617342, 81631382] 16355 81312560 = some 81631382 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_16419 : CheckedPrefix 16419 81948516 :=
  extend_prefix prefix_through_16387 (show checkRows [81639062, 81649970, 81655890, 81671802, 81677258, 81692234, 81699254, 81707990, 81716186, 81731702, 81737162, 81752342, 81758742, 81767142, 81775146, 81791154, 81796618, 81808906, 81816466, 81827398, 81834406, 81850486, 81854854, 81871264, 81878704, 81889644, 81897540, 81908628, 81913812, 81930228, 81938436, 81948516] 16387 81631382 = some 81948516 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_16451 : CheckedPrefix 16451 82270852 :=
  extend_prefix prefix_through_16419 (show checkRows [81955076, 81971496, 81975720, 81990640, 81998848, 82007488, 82015468, 82031894, 82037222, 82051298, 82057538, 82068490, 82075978, 82092410, 82097330, 82109714, 82116746, 82127702, 82135920, 82151376, 82155728, 82171728, 82179948, 82189020, 82197240, 82207800, 82213280, 82229726, 82237918, 82248882, 82254402, 82270852] 16419 81948516 = some 82270852 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_16483 : CheckedPrefix 16483 82592610 :=
  extend_prefix prefix_through_16451 (show checkRows [82276324, 82292776, 82300552, 82309320, 82316360, 82330460, 82335500, 82351700, 82358276, 82368716, 82376946, 82393146, 82397850, 82410522, 82418754, 82428714, 82436546, 82452590, 82456910, 82469870, 82477710, 82487502, 82495738, 82508898, 82514386, 82530862, 82537222, 82548202, 82554730, 82571210, 82576490, 82592610] 16451 82270852 = some 82592610 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_16515 : CheckedPrefix 16515 82907550 :=
  extend_prefix prefix_through_16483 (show checkRows [82600194, 82607682, 82615924, 82632410, 82637882, 82652862, 82659006, 82669478, 82675958, 82692450, 82697946, 82711138, 82719378, 82729314, 82737378, 82751514, 82755514, 82771418, 82779410, 82790410, 82798658, 82811858, 82816538, 82832058, 82840310, 82851314, 82857362, 82871402, 82876778, 82890890, 82898766, 82907550] 16483 82592610 = some 82907550 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_16547 : CheckedPrefix 16547 83234476 :=
  extend_prefix prefix_through_16515 (show checkRows [82915806, 82932042, 82937546, 82954064, 82959632, 82970644, 82978144, 82992544, 82997728, 83010928, 83019190, 83028622, 83036878, 83053406, 83057438, 83073638, 83081902, 83091862, 83098942, 83112166, 83117158, 83132954, 83141222, 83151878, 83158486, 83171734, 83177242, 83193482, 83200842, 83209658, 83217930, 83234476] 16515 82907550 = some 83234476 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_16579 : CheckedPrefix 16579 83557256 :=
  extend_prefix prefix_through_16547 (show checkRows [83239180, 83253436, 83260036, 83271052, 83279324, 83295876, 83301156, 83311236, 83319512, 83330548, 83338324, 83354284, 83358508, 83375068, 83381620, 83392660, 83400660, 83413908, 83418908, 83435474, 83443250, 83452682, 83459306, 83475578, 83481098, 83497670, 83505956, 83513636, 83520548, 83535508, 83541016, 83557256] 16547 83234476 = some 83557256 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_16611 : CheckedPrefix 16611 83875026 :=
  extend_prefix prefix_through_16579 (show checkRows [83563880, 83574932, 83583222, 83596686, 83602206, 83614926, 83623218, 83633586, 83640306, 83656530, 83660274, 83676466, 83684146, 83695206, 83703502, 83716774, 83722294, 83736514, 83744578, 83754618, 83761178, 83776490, 83782022, 83798624, 83805728, 83814368, 83821892, 83838498, 83844002, 83859618, 83865618, 83875026] 16579 83557256 = some 83875026 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_16643 : CheckedPrefix 16643 84202348 :=
  extend_prefix prefix_through_16611 (show checkRows [83883330, 83899458, 83904498, 83917786, 83925706, 83936346, 83943462, 83960080, 83964496, 83979596, 83987906, 83998982, 84007286, 84018086, 84023270, 84038606, 84046918, 84057478, 84064126, 84080756, 84085076, 84101708, 84110024, 84118888, 84127204, 84143584, 84148920, 84163176, 84169320, 84180156, 84188268, 84202348] 16611 83875026 = some 84202348 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_16675 : CheckedPrefix 16675 84526638 :=
  extend_prefix prefix_through_16643 (show checkRows [84207532, 84220844, 84227564, 84238244, 84246564, 84263212, 84267532, 84284182, 84292102, 84300742, 84308302, 84321622, 84327158, 84343814, 84352142, 84363230, 84368606, 84385266, 84390818, 84406586, 84414914, 84422914, 84430594, 84444874, 84450418, 84466798, 84473462, 84484574, 84492894, 84509566, 84514318, 84526638] 16643 84202348 = some 84526638 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_16707 : CheckedPrefix 16707 84849352 :=
  extend_prefix prefix_through_16675 (show checkRows [84534198, 84544566, 84552606, 84567990, 84572406, 84586698, 84594582, 84605406, 84613470, 84626350, 84631858, 84646258, 84653362, 84664486, 84671158, 84687848, 84692936, 84709628, 84717468, 84724956, 84733300, 84749656, 84754496, 84771194, 84777834, 84788346, 84795498, 84812200, 84817576, 84829864, 84838216, 84849352] 16675 84526638 = some 84849352 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_16739 : CheckedPrefix 16739 85176930 :=
  extend_prefix prefix_through_16707 (show checkRows [84857704, 84870304, 84874752, 84890464, 84898816, 84909940, 84918100, 84931468, 84936220, 84952636, 84960340, 84971484, 84977244, 84993216, 84998784, 85013112, 85021176, 85030056, 85038418, 85054714, 85059834, 85076562, 85082274, 85091634, 85099730, 85115858, 85121434, 85134818, 85143170, 85152722, 85161090, 85176930] 16707 84849352 = some 85176930 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_16771 : CheckedPrefix 16771 85503284 :=
  extend_prefix prefix_through_16739 (show checkRows [85181250, 85197990, 85205590, 85216750, 85223086, 85235630, 85241210, 85257956, 85266068, 85277228, 85283828, 85298180, 85303748, 85318968, 85327344, 85336272, 85344392, 85359848, 85364384, 85381142, 85387830, 85398630, 85406246, 85423008, 85428048, 85439520, 85447720, 85458412, 85466732, 85483052, 85487084, 85503284] 16739 85176930 = some 85503284 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_16803 : CheckedPrefix 16803 85827864 :=
  extend_prefix prefix_through_16771 (show checkRows [85510460, 85521640, 85530026, 85542026, 85547594, 85563470, 85571858, 85580690, 85587394, 85603906, 85609498, 85624978, 85633362, 85642290, 85648770, 85665556, 85671148, 85687672, 85694008, 85704760, 85713152, 85727540, 85733120, 85746552, 85753464, 85763624, 85771760, 85788296, 85792136, 85808568, 85816668, 85827864] 16771 85503284 = some 85827864 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_16835 : CheckedPrefix 16835 86153540 :=
  extend_prefix prefix_through_16803 (show checkRows [85836264, 85849704, 85855304, 85869710, 85877310, 85887630, 85894190, 85911000, 85916592, 85931376, 85938576, 85946928, 85955328, 85971828, 85977432, 85992612, 85999108, 86008612, 86016364, 86033186, 86038786, 86052226, 86060414, 86071334, 86078534, 86095362, 86099202, 86116032, 86124416, 86135216, 86143172, 86153540] 16803 85827864 = some 86153540 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_16867 : CheckedPrefix 16867 86482800 :=
  extend_prefix prefix_through_16835 (show checkRows [86158820, 86175396, 86183814, 86195034, 86201754, 86217054, 86221854, 86238696, 86247116, 86256092, 86264514, 86280354, 86285538, 86299314, 86306034, 86316914, 86324554, 86340502, 86346014, 86359494, 86366550, 86377782, 86386210, 86402314, 86406794, 86422346, 86430776, 86439416, 86447096, 86460584, 86466200, 86482800] 16835 86153540 = some 86482800 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_16899 : CheckedPrefix 16899 86809458 :=
  extend_prefix prefix_through_16867 (show checkRows [86491232, 86502476, 86508236, 86525106, 86530290, 86546758, 86553718, 86562718, 86571154, 86585614, 86590990, 86607868, 86614588, 86625148, 86633200, 86650082, 86654834, 86667074, 86675516, 86685884, 86694324, 86711212, 86715708, 86729316, 86737476, 86748732, 86757178, 86770138, 86775258, 86791818, 86798538, 86809458] 16867 86482800 = some 86809458 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_16931 : CheckedPrefix 16931 87142268 :=
  extend_prefix prefix_through_16899 (show checkRows [86815698, 86832598, 86838214, 86855116, 86863564, 86870956, 86879224, 86893784, 86899416, 86915832, 86922168, 86933436, 86940636, 86956236, 86961872, 86974544, 86983000, 86994276, 87001956, 87016452, 87020868, 87037788, 87046248, 87057528, 87065988, 87079508, 87083828, 87100754, 87108850, 87118570, 87125338, 87142268] 16899 86809458 = some 87142268 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_16963 : CheckedPrefix 16963 87471614 :=
  extend_prefix prefix_through_16931 (show checkRows [87147516, 87161436, 87169902, 87178926, 87186990, 87203926, 87209566, 87225190, 87230470, 87241762, 87249994, 87266936, 87272568, 87286120, 87294328, 87303976, 87311968, 87327904, 87332384, 87346904, 87354680, 87365980, 87373204, 87386764, 87392380, 87408760, 87417040, 87428344, 87435000, 87449532, 87454652, 87471614] 16931 87142268 = some 87471614 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_16995 : CheckedPrefix 16995 87798162 :=
  extend_prefix prefix_through_16963 (show checkRows [87480094, 87488158, 87496126, 87511858, 87516658, 87533318, 87540102, 87551414, 87559898, 87575318, 87580598, 87592118, 87600598, 87611914, 87619738, 87636716, 87641228, 87658208, 87665480, 87675848, 87683528, 87696632, 87701960, 87718946, 87727106, 87736802, 87743594, 87759266, 87764834, 87781826, 87790002, 87798162] 16963 87471614 = some 87798162 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_17027 : CheckedPrefix 17027 88132122 :=
  extend_prefix prefix_through_16995 (show checkRows [87805434, 87821670, 87827334, 87844054, 87850454, 87861782, 87870282, 87884814, 87889998, 87902814, 87910534, 87921870, 87930366, 87947070, 87950958, 87967968, 87976472, 87987496, 87995776, 88008896, 88014560, 88026080, 88034396, 88045196, 88051532, 88068552, 88074224, 88090632, 88097544, 88106584, 88115096, 88132122] 16995 87798162 = some 88132122 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_17059 : CheckedPrefix 17059 88465266 :=
  extend_prefix prefix_through_17027 (show checkRows [88137162, 88154190, 88160430, 88170150, 88178662, 88195694, 88201006, 88214630, 88223146, 88234486, 88241782, 88257262, 88261742, 88278782, 88287302, 88296806, 88305326, 88316990, 88322666, 88339712, 88348232, 88359596, 88365596, 88381372, 88386076, 88403128, 88411654, 88420726, 88428406, 88444966, 88450650, 88465266] 17027 88132122 = some 88465266 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_17091 : CheckedPrefix 17091 88793490 :=
  extend_prefix prefix_through_17059 (show checkRows [88472082, 88482202, 88490266, 88507066, 88512682, 88526330, 88533194, 88544570, 88552570, 88568170, 88572714, 88589346, 88597026, 88606746, 88615282, 88628922, 88634610, 88651686, 88660224, 88671608, 88677368, 88692488, 88697672, 88713192, 88721732, 88730180, 88738722, 88753362, 88758994, 88775318, 88782150, 88793490] 17059 88465266 = some 88793490 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_17123 : CheckedPrefix 17123 89130016 :=
  extend_prefix prefix_through_17091 (show checkRows [88802034, 88819126, 88823446, 88836022, 88844566, 88855606, 88863970, 88881068, 88885388, 88900004, 88908036, 88919436, 88927980, 88940380, 88946080, 88963186, 88969810, 88981210, 88987706, 89004506, 89009786, 89026634, 89034950, 89042726, 89050486, 89067602, 89073290, 89088266, 89095050, 89105562, 89112894, 89130016] 17091 88793490 = some 89130016 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_17155 : CheckedPrefix 17155 89461022 :=
  extend_prefix prefix_through_17123 (show checkRows [89135720, 89149320, 89157882, 89168202, 89176762, 89191438, 89195998, 89212630, 89221194, 89232614, 89240510, 89253534, 89258142, 89275278, 89282478, 89293454, 89300302, 89317102, 89322814, 89336854, 89345422, 89354494, 89363066, 89378882, 89384594, 89400174, 89406054, 89417486, 89425934, 89442062, 89447774, 89461022] 17123 89130016 = some 89461022 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_17187 : CheckedPrefix 17187 89791906 :=
  extend_prefix prefix_through_17155 (show checkRows [89469598, 89478670, 89486854, 89504012, 89507852, 89524882, 89533462, 89544898, 89552242, 89565970, 89571690, 89588856, 89596920, 89608056, 89614456, 89627776, 89633392, 89649232, 89657512, 89666632, 89674696, 89691592, 89696488, 89713208, 89720072, 89730896, 89738596, 89755778, 89761474, 89773234, 89781154, 89791906] 17155 89461022 = some 89791906 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_17219 : CheckedPrefix 17219 90132710 :=
  extend_prefix prefix_through_17187 (show checkRows [89800498, 89817686, 89822246, 89839436, 89846780, 89857180, 89865776, 89878736, 89884464, 89901040, 89909638, 89918710, 89925430, 89942362, 89947882, 89965084, 89972124, 89980764, 89988132, 90005338, 90011050, 90028258, 90035138, 90046610, 90054530, 90069278, 90074678, 90087158, 90095734, 90107206, 90115814, 90132710] 17187 89791906 = some 90132710 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_17251 : CheckedPrefix 17251 90466860 :=
  extend_prefix prefix_through_17219 (show checkRows [90136550, 90152742, 90161166, 90172646, 90181254, 90193734, 90198774, 90212766, 90221118, 90232602, 90239490, 90256720, 90262448, 90278756, 90286136, 90295304, 90303584, 90319244, 90324236, 90341474, 90348354, 90358194, 90366546, 90383346, 90389082, 90402874, 90411496, 90422992, 90429712, 90446548, 90450948, 90466860] 17219 90132710 = some 90466860 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_17283 : CheckedPrefix 17283 90799214 :=
  extend_prefix prefix_through_17251 (show checkRows [90474996, 90486336, 90494962, 90505714, 90511458, 90528714, 90537342, 90547782, 90554678, 90571478, 90576374, 90593294, 90601166, 90610366, 90618814, 90635494, 90641246, 90656042, 90662282, 90673082, 90681146, 90697646, 90703402, 90717202, 90724594, 90735202, 90743626, 90760402, 90765010, 90780710, 90789350, 90799214] 17251 90466860 = some 90799214 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_17315 : CheckedPrefix 17315 91137108 :=
  extend_prefix prefix_through_17283 (show checkRows [90807502, 90821326, 90826870, 90843806, 90852446, 90863198, 90868382, 90885672, 90890872, 90908164, 90916810, 90926026, 90934122, 90948906, 90954486, 90971784, 90978664, 90989896, 90998296, 91012816, 91017712, 91031552, 91039680, 91051200, 91059852, 91076232, 91080840, 91095672, 91104312, 91115400, 91123260, 91137108] 17283 90799214 = some 91137108 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_17347 : CheckedPrefix 17347 91474180 :=
  extend_prefix prefix_through_17315 (show checkRows [91142292, 91159608, 91167024, 91178024, 91184936, 91202256, 91208028, 91224316, 91232716, 91239916, 91248578, 91265904, 91271376, 91286496, 91293424, 91304656, 91312072, 91329404, 91335128, 91348992, 91356832, 91368388, 91377056, 91391912, 91396264, 91413604, 91420996, 91432036, 91440676, 91454548, 91459420, 91474180] 17315 91137108 = some 91474180 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_17379 : CheckedPrefix 17379 91812804 :=
  extend_prefix prefix_through_17347 (show checkRows [91482852, 91494416, 91501336, 91518686, 91524446, 91538702, 91547378, 91555826, 91564502, 91580822, 91586062, 91603420, 91609180, 91620736, 91629416, 91646504, 91652288, 91665488, 91673696, 91683608, 91691576, 91707356, 91711964, 91728708, 91737108, 91748688, 91755600, 91769400, 91775160, 91792536, 91801224, 91812804] 17347 91474180 = some 91812804 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_17411 : CheckedPrefix 17411 92152114 :=
  extend_prefix prefix_through_17379 (show checkRows [91819044, 91832724, 91838516, 91855898, 91864218, 91872858, 91881550, 91898936, 91903688, 91921076, 91927700, 91937300, 91945988, 91963380, 91968708, 91980468, 91989164, 92000756, 92009454, 92026590, 92031070, 92048470, 92055190, 92066790, 92074998, 92088686, 92094482, 92110394, 92118586, 92128522, 92135482, 92152114] 17379 91812804 = some 92152114 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_17443 : CheckedPrefix 17443 92492416 :=
  extend_prefix prefix_through_17411 (show checkRows [92157914, 92173734, 92182440, 92191512, 92198952, 92216368, 92222172, 92239590, 92245926, 92257538, 92265938, 92279978, 92285258, 92298058, 92306770, 92318002, 92326714, 92343514, 92347450, 92364880, 92373592, 92384248, 92392564, 92405204, 92411012, 92425364, 92434082, 92445706, 92452618, 92469790, 92474974, 92492416] 17411 92152114 = some 92492416 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_17475 : CheckedPrefix 17475 92828522 :=
  extend_prefix prefix_through_17443 (show checkRows [92499808, 92509104, 92516304, 92533440, 92539248, 92556696, 92563656, 92573592, 92582316, 92599176, 92604992, 92618952, 92627672, 92637792, 92644848, 92659824, 92664432, 92680956, 92689686, 92701326, 92709678, 92721630, 92727230, 92744696, 92752616, 92764244, 92771228, 92788698, 92793306, 92810506, 92819242, 92828522] 17443 92492416 = some 92828522 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_17507 : CheckedPrefix 17507 93170784 :=
  extend_prefix prefix_through_17475 (show checkRows [92836714, 92854190, 92860010, 92873570, 92879906, 92891558, 92900298, 92917780, 92923300, 92936164, 92943652, 92954740, 92963476, 92980964, 92985124, 93002614, 93011358, 93020766, 93029512, 93043504, 93049336, 93066832, 93074896, 93085912, 93091912, 93107032, 93112864, 93129584, 93138320, 93147632, 93156384, 93170784] 17475 92828522 = some 93170784 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_17539 : CheckedPrefix 17539 93513012 :=
  extend_prefix prefix_through_17507 (show checkRows [93176616, 93194124, 93200652, 93211404, 93219324, 93236544, 93241512, 93254952, 93263352, 93275028, 93283308, 93300826, 93305434, 93320446, 93329206, 93339646, 93347710, 93361710, 93367254, 93383734, 93391222, 93402906, 93409914, 93427026, 93432858, 93450106, 93458066, 93466034, 93474738, 93489858, 93495474, 93513012] 17507 93170784 = some 93513012 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_17571 : CheckedPrefix 17571 93851086 :=
  extend_prefix prefix_through_17539 (show checkRows [93520020, 93531708, 93539184, 93556344, 93561720, 93574040, 93582500, 93594196, 93602676, 93616932, 93621252, 93638802, 93647570, 93659270, 93667850, 93681890, 93686210, 93703490, 93712268, 93723968, 93730976, 93747488, 93753340, 93767164, 93775944, 93785304, 93794086, 93810046, 93815806, 93833374, 93839374, 93851086] 17539 93513012 = some 93851086 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_17603 : CheckedPrefix 17603 94197758 :=
  extend_prefix prefix_through_17571 (show checkRows [93859446, 93877018, 93882618, 93895578, 93903690, 93913410, 93920770, 93938348, 93943020, 93960600, 93969184, 93980904, 93988392, 94002456, 94008312, 94025448, 94034240, 94043840, 94050872, 94065908, 94071764, 94089044, 94097360, 94105808, 94114336, 94131932, 94136948, 94154546, 94160946, 94172678, 94180790, 94197758] 17571 93851086 = some 94197758 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_17635 : CheckedPrefix 17635 94536490 :=
  extend_prefix prefix_through_17603 (show checkRows [94203590, 94215638, 94224440, 94236176, 94244576, 94262184, 94266872, 94282872, 94289784, 94300800, 94309606, 94322566, 94328422, 94345738, 94354142, 94364198, 94371238, 94388530, 94393810, 94411432, 94420240, 94429440, 94436988, 94454614, 94459990, 94476310, 94483030, 94494766, 94502830, 94516510, 94522386, 94536490] 17603 94197758 = some 94536490 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_17667 : CheckedPrefix 17667 94878720 :=
  extend_prefix prefix_through_17635 (show checkRows [94545306, 94557062, 94565880, 94582920, 94586952, 94602264, 94611084, 94622844, 94630844, 94644956, 94650460, 94665580, 94674396, 94685628, 94692668, 94709372, 94715252, 94732640, 94739552, 94748032, 94756856, 94774512, 94780344, 94798002, 94805058, 94814802, 94823632, 94840240, 94845872, 94860000, 94867920, 94878720] 17635 94536490 = some 94878720 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_17699 : CheckedPrefix 17699 95225696 :=
  extend_prefix prefix_through_17667 (show checkRows [94886280, 94903948, 94908268, 94925468, 94934116, 94945540, 94954376, 94966376, 94972256, 94988316, 94997154, 95008634, 95014778, 95032458, 95037498, 95055180, 95064020, 95073380, 95081948, 95098844, 95104124, 95118488, 95125208, 95137000, 95145844, 95162164, 95168056, 95182208, 95189696, 95200768, 95209616, 95225696] 17667 94878720 = some 95225696 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_17731 : CheckedPrefix 17731 95570000 :=
  extend_prefix prefix_through_17699 (show checkRows [95230336, 95247436, 95256068, 95266148, 95274996, 95289156, 95294580, 95312286, 95320638, 95332442, 95337722, 95355146, 95360906, 95378618, 95386938, 95396378, 95404946, 95420126, 95426030, 95441486, 95448558, 95459238, 95468098, 95485306, 95490346, 95504506, 95513368, 95524528, 95533360, 95551088, 95555792, 95570000] 17699 95225696 = some 95570000 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_17763 : CheckedPrefix 17763 95914592 :=
  extend_prefix prefix_through_17731 (show checkRows [95577200, 95588464, 95597330, 95611514, 95617418, 95635154, 95642714, 95654378, 95661466, 95678938, 95684850, 95700970, 95709834, 95717322, 95725710, 95743456, 95748832, 95766580, 95773580, 95785100, 95792684, 95809964, 95815324, 95829052, 95837500, 95849332, 95857516, 95872132, 95876740, 95894500, 95903192, 95914592] 17731 95570000 = some 95914592 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_17795 : CheckedPrefix 17795 96262002 :=
  extend_prefix prefix_through_17763 (show checkRows [95923472, 95934992, 95939960, 95957456, 95966336, 95978180, 95985284, 96001676, 96007596, 96022824, 96031710, 96041070, 96049070, 96066206, 96072130, 96089114, 96095162, 96107014, 96115366, 96133148, 96138332, 96152556, 96161448, 96170688, 96179580, 96197368, 96202104, 96219894, 96228726, 96240570, 96247770, 96262002] 17763 95914592 = some 96262002 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_17827 : CheckedPrefix 17827 96608494 :=
  extend_prefix prefix_through_17795 (show checkRows [96267930, 96283914, 96291994, 96303130, 96310170, 96325422, 96330966, 96347814, 96356714, 96366202, 96374770, 96392576, 96397568, 96413748, 96420276, 96432144, 96440784, 96458172, 96464108, 96476300, 96484620, 96496496, 96505196, 96522740, 96527060, 96544560, 96551688, 96562632, 96571528, 96584728, 96590668, 96608494] 17795 96262002 = some 96608494 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_17859 : CheckedPrefix 17859 96953340 :=
  extend_prefix prefix_through_17827 (show checkRows [96617406, 96627558, 96634686, 96650886, 96656822, 96673590, 96682230, 96691190, 96698246, 96716082, 96722022, 96739860, 96746964, 96758196, 96766296, 96781584, 96787528, 96801304, 96810226, 96822106, 96830554, 96847018, 96850858, 96868708, 96877632, 96888432, 96897168, 96911448, 96917208, 96932508, 96941436, 96953340] 17827 96608494 = some 96953340 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_17891 : CheckedPrefix 17891 97303480 :=
  extend_prefix prefix_through_17859 (show checkRows [96959964, 96977436, 96982908, 97000770, 97007490, 97016994, 97025926, 97042726, 97048678, 97066274, 97073418, 97082922, 97091850, 97109370, 97115310, 97127310, 97135950, 97147550, 97155206, 97172126, 97176862, 97194742, 97203682, 97215598, 97223982, 97236078, 97241478, 97258758, 97266822, 97278438, 97285590, 97303480] 17859 96953340 = some 97303480 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_17923 : CheckedPrefix 17923 97652440 :=
  extend_prefix prefix_through_17891 (show checkRows [97308520, 97325768, 97334304, 97343840, 97352784, 97369044, 97374660, 97389996, 97397116, 97407484, 97416434, 97434336, 97440288, 97454608, 97462276, 97473868, 97481788, 97499696, 97504448, 97522358, 97531310, 97541534, 97549646, 97563974, 97569942, 97585782, 97593942, 97604742, 97610886, 97628806, 97634518, 97652440] 17891 97303480 = some 97652440 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_17955 : CheckedPrefix 17955 97995562 :=
  extend_prefix prefix_through_17923 (show checkRows [97661400, 97670920, 97679882, 97693994, 97699898, 97717826, 97724306, 97735898, 97744862, 97762490, 97767530, 97780970, 97789322, 97801274, 97810242, 97828180, 97832404, 97846324, 97855294, 97867254, 97876222, 97890046, 97896022, 97913702, 97921382, 97932902, 97940062, 97957366, 97962486, 97979046, 97987786, 97995562] 17923 97652440 = some 97995562 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_17987 : CheckedPrefix 17987 98350084 :=
  extend_prefix prefix_through_17955 (show checkRows [98004406, 98022362, 98028122, 98046080, 98053248, 98065220, 98072912, 98088312, 98094288, 98108656, 98116936, 98128584, 98137560, 98151960, 98156744, 98174714, 98183698, 98195674, 98203234, 98217594, 98222682, 98240658, 98249458, 98260498, 98267218, 98285198, 98291030, 98306402, 98315362, 98324002, 98332098, 98350084] 17955 97995562 = some 98350084 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_18019 : CheckedPrefix 18019 98700940 :=
  extend_prefix prefix_through_17987 (show checkRows [98356076, 98374064, 98380208, 98392196, 98400452, 98417480, 98423476, 98437396, 98445556, 98455828, 98464826, 98482346, 98487146, 98504718, 98513718, 98524982, 98532686, 98545934, 98551934, 98568294, 98577294, 98588382, 98595582, 98610342, 98615958, 98633970, 98642976, 98652576, 98661568, 98679124, 98683444, 98700940] 17987 98350084 = some 98700940 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_18051 : CheckedPrefix 18051 99049398 :=
  extend_prefix prefix_through_18019 (show checkRows [98707596, 98719608, 98728618, 98746306, 98752306, 98764546, 98773558, 98785570, 98794582, 98810862, 98815662, 98831214, 98838606, 98850626, 98859446, 98873870, 98879846, 98896806, 98905486, 98915782, 98922182, 98940222, 98945982, 98964024, 98972328, 98981928, 98989656, 99007702, 99013590, 99031638, 99038478, 99049398] 18019 98700940 = some 99049398 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_18083 : CheckedPrefix 18083 99402976 :=
  extend_prefix prefix_through_18051 (show checkRows [99058422, 99073890, 99079458, 99093186, 99101826, 99112914, 99121942, 99140000, 99144032, 99162092, 99170292, 99182280, 99191304, 99205752, 99211772, 99226556, 99235588, 99246964, 99253588, 99270580, 99276580, 99292180, 99299920, 99309520, 99318556, 99336632, 99342352, 99360152, 99367320, 99377400, 99386440, 99402976] 18051 99049398 = some 99402976 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_18115 : CheckedPrefix 18115 99753834 :=
  extend_prefix prefix_through_18083 (show checkRows [99408416, 99422880, 99431922, 99443978, 99450890, 99468978, 99473730, 99491514, 99500558, 99512222, 99521078, 99532118, 99537494, 99555590, 99564638, 99576698, 99583898, 99601190, 99606350, 99623990, 99632630, 99641590, 99649810, 99666946, 99672970, 99687226, 99694466, 99706538, 99715562, 99733310, 99739346, 99753834] 18083 99402976 = some 99753834 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_18147 : CheckedPrefix 18147 100104706 :=
  extend_prefix prefix_through_18115 (show checkRows [99761586, 99772386, 99781444, 99799562, 99804362, 99822482, 99830162, 99840506, 99849130, 99863130, 99868746, 99886872, 99895032, 99907116, 99913164, 99931294, 99937334, 99955466, 99964532, 99973172, 99982236, 99997776, 100003820, 100019180, 100026428, 100038520, 100047352, 100065494, 100070678, 100084358, 100093178, 100104706] 18115 99753834 = some 100104706 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_18179 : CheckedPrefix 18179 100460466 :=
  extend_prefix prefix_through_18147 (show checkRows [100113058, 100131206, 100135606, 100151158, 100160230, 100172326, 100181062, 100195582, 100201214, 100219034, 100226810, 100238914, 100246146, 100261266, 100267314, 100284994, 100293562, 100301818, 100310578, 100328218, 100334266, 100352434, 100359298, 100371394, 100378354, 100395442, 100401010, 100415530, 100424490, 100436298, 100445178, 100460466] 18147 100104706 = some 100460466 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_18211 : CheckedPrefix 18211 100815940 :=
  extend_prefix prefix_through_18179 (show checkRows [100465266, 100483446, 100492536, 100502616, 100511704, 100526248, 100531432, 100548208, 100557300, 100568892, 100575676, 100593866, 100599914, 100614698, 100622958, 100632654, 100641750, 100659330, 100665378, 100683576, 100689336, 100701468, 100710072, 100728000, 100733760, 100746960, 100756062, 100765854, 100774942, 100792882, 100797730, 100815940] 18179 100460466 = some 100815940 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_18243 : CheckedPrefix 18243 101166086 :=
  extend_prefix prefix_through_18211 (show checkRows [100824676, 100835860, 100843660, 100858228, 100863508, 100881724, 100890832, 100902976, 100910256, 100924944, 100931016, 100949238, 100957686, 100967406, 100975806, 100992366, 100997406, 101015634, 101022922, 101034754, 101043490, 101061722, 101067794, 101080274, 101089106, 101101262, 101109542, 101125382, 101129990, 101146118, 101153930, 101166086] 18211 100815940 = some 101166086 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_18275 : CheckedPrefix 18275 101524130 :=
  extend_prefix prefix_through_18243 (show checkRows [101175206, 101189286, 101195366, 101213286, 101222406, 101231766, 101238966, 101257216, 101262832, 101281084, 101290210, 101299938, 101307714, 101325970, 101331666, 101348406, 101354966, 101367134, 101375846, 101391494, 101397574, 101411014, 101420146, 101432322, 101441454, 101459722, 101463754, 101480254, 101489374, 101501554, 101510690, 101524130] 18243 101166086 = some 101524130 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_18307 : CheckedPrefix 18307 101880396 :=
  extend_prefix prefix_through_18275 (show checkRows [101530218, 101545842, 101553618, 101565786, 101573082, 101591082, 101596602, 101614450, 101622274, 101631426, 101640306, 101658592, 101664640, 101682928, 101689888, 101699392, 101707968, 101724588, 101730684, 101745316, 101754460, 101765908, 101773744, 101791384, 101796184, 101814484, 101823634, 101835834, 101843514, 101856042, 101862090, 101880396] 18275 101524130 = some 101880396 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_18339 : CheckedPrefix 18339 102235342 :=
  extend_prefix prefix_through_18307 (show checkRows [101889108, 101900564, 101907884, 101926194, 101931378, 101949690, 101958846, 101967486, 101976126, 101993022, 101998902, 102014598, 102021894, 102033654, 102042814, 102060814, 102066910, 102081550, 102088270, 102100110, 102108846, 102127174, 102131590, 102149102, 102158266, 102168634, 102177610, 102191434, 102197514, 102214174, 102223118, 102235342] 18307 101880396 = some 102235342 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_18371 : CheckedPrefix 18371 102594370 :=
  extend_prefix prefix_through_18339 (show checkRows [102241582, 102259922, 102266030, 102281774, 102290942, 102300718, 102309890, 102325610, 102331130, 102349110, 102356430, 102368658, 102377298, 102395650, 102400402, 102415082, 102423530, 102435290, 102444266, 102460946, 102465554, 102480674, 102489854, 102502094, 102511274, 102525962, 102532082, 102550448, 102558128, 102569360, 102576000, 102594370] 18339 102235342 = some 102594370 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_18403 : CheckedPrefix 18403 102951080 :=
  extend_prefix prefix_through_18371 (show checkRows [102600490, 102617878, 102627064, 102635464, 102644648, 102660840, 102666960, 102685338, 102692682, 102703802, 102711002, 102728762, 102734874, 102749578, 102758426, 102770630, 102779822, 102794942, 102799838, 102817830, 102825750, 102838010, 102846650, 102860186, 102865370, 102883766, 102892964, 102905228, 102912268, 102930668, 102936800, 102951080] 18371 102594370 = some 102951080 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_18435 : CheckedPrefix 18435 103306128 :=
  extend_prefix prefix_through_18403 (show checkRows [102959984, 102969776, 102978978, 102997074, 103002642, 103020562, 103026850, 103037794, 103046998, 103065410, 103070810, 103084922, 103094122, 103104634, 103113842, 103131986, 103136882, 103153730, 103162730, 103174346, 103182074, 103195274, 103201178, 103219604, 103228244, 103240528, 103247440, 103263232, 103269376, 103287808, 103296304, 103306128] 18403 102951080 = some 103306128 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_18467 : CheckedPrefix 18467 103671388 :=
  extend_prefix prefix_through_18435 (show checkRows [103314488, 103332644, 103337900, 103356338, 103363698, 103375974, 103385194, 103403636, 103409460, 103420980, 103429780, 103439860, 103449076, 103466536, 103471336, 103489786, 103497682, 103509982, 103519208, 103533968, 103540112, 103558568, 103566948, 103577460, 103584180, 103602640, 103608400, 103626328, 103635544, 103645384, 103653292, 103671388] 18435 103306128 = some 103671388 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_18499 : CheckedPrefix 18499 104029802 :=
  extend_prefix prefix_through_18467 (show checkRows [103677220, 103693060, 103700444, 103712404, 103721636, 103735748, 103741904, 103756664, 103765544, 103777856, 103787094, 103804470, 103808310, 103826790, 103836030, 103848030, 103857270, 103872054, 103877670, 103892574, 103901814, 103914138, 103921362, 103937762, 103943570, 103962062, 103969982, 103979774, 103988478, 104006574, 104012738, 104029802] 18467 103671388 = some 104029802 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_18531 : CheckedPrefix 18531 104386238 :=
  extend_prefix prefix_through_18499 (show checkRows [104037002, 104047562, 104055682, 104074184, 104080328, 104095128, 104103876, 104115756, 104123676, 104141880, 104146808, 104165040, 104173488, 104184048, 104193304, 104205448, 104211616, 104230132, 104239148, 104251492, 104258884, 104277404, 104282696, 104301218, 104309618, 104318258, 104327306, 104345546, 104351690, 104367566, 104374478, 104386238] 18499 104029802 = some 104386238 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_18563 : CheckedPrefix 18563 104751516 :=
  extend_prefix prefix_through_18531 (show checkRows [104395198, 104413258, 104419434, 104432874, 104440794, 104452746, 104460666, 104479204, 104484100, 104502640, 104511712, 104522296, 104530936, 104545768, 104551368, 104568808, 104578080, 104590392, 104596632, 104613744, 104619920, 104638472, 104647748, 104657636, 104666912, 104681312, 104687492, 104705708, 104712876, 104724668, 104733948, 104751516] 18531 104386238 = some 104751516 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_18595 : CheckedPrefix 18595 105111406 :=
  extend_prefix prefix_through_18563 (show checkRows [104756124, 104770476, 104779758, 104792130, 104800530, 104818470, 104823414, 104839290, 104848574, 104860574, 104869574, 104884414, 104890462, 104907598, 104915554, 104926794, 104934218, 104951690, 104957522, 104976104, 104984904, 104993256, 105002548, 105021134, 105027326, 105045246, 105051486, 105063878, 105071750, 105090342, 105096534, 105111406] 18563 104751516 = some 105111406 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_18627 : CheckedPrefix 18627 105469308 :=
  extend_prefix prefix_through_18595 (show checkRows [105120702, 105133098, 105141834, 105157770, 105162570, 105178410, 105187510, 105198742, 105208042, 105222682, 105227986, 105245762, 105255058, 105267462, 105274902, 105292974, 105298494, 105314442, 105323482, 105332698, 105341242, 105359858, 105365794, 105383938, 105389986, 105402394, 105411704, 105428624, 105434768, 105449568, 105458676, 105469308] 18595 105111406 = some 105469308 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_18659 : CheckedPrefix 18659 105835692 :=
  extend_prefix prefix_through_18627 (show checkRows [105478620, 105495804, 105500556, 105518556, 105527260, 105539680, 105546940, 105561844, 105568052, 105586688, 105596006, 105607670, 105615094, 105631066, 105636778, 105655138, 105664186, 105673146, 105682468, 105700444, 105705628, 105723164, 105730604, 105743036, 105752360, 105770180, 105776396, 105787916, 105796236, 105808656, 105817476, 105835692] 18627 105469308 = some 105835692 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_18691 : CheckedPrefix 18691 106199452 :=
  extend_prefix prefix_through_18659 (show checkRows [105840652, 105859312, 105866872, 105879312, 105888640, 105903568, 105909328, 105926288, 105934880, 105945464, 105952928, 105971598, 105977806, 105996146, 106005482, 106015322, 106022714, 106040390, 106046030, 106064708, 106072164, 106083636, 106092976, 106107952, 106114144, 106128544, 106137886, 106150342, 106159558, 106176538, 106180762, 106199452] 18659 105835692 = some 106199452 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_18723 : CheckedPrefix 18723 106561846 :=
  extend_prefix prefix_through_18691 (show checkRows [106208796, 106220676, 106229292, 106244244, 106250004, 106266024, 106275372, 106287252, 106293652, 106312352, 106318580, 106336908, 106344876, 106354284, 106363392, 106380648, 106386880, 106405184, 106412664, 106422384, 106431736, 106450448, 106456684, 106470796, 106480152, 106491864, 106499844, 106518562, 106523170, 106541602, 106549522, 106561846] 18691 106199452 = some 106561846 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_18755 : CheckedPrefix 18755 106925176 :=
  extend_prefix prefix_through_18723 (show checkRows [106570846, 106583566, 106589806, 106608166, 106617526, 106630006, 106637494, 106656224, 106661552, 106677152, 106685216, 106695200, 106704560, 106722800, 106729028, 106745084, 106752572, 106765064, 106774434, 106793176, 106798776, 106813032, 106820376, 106832868, 106841940, 106860688, 106865688, 106883320, 106892664, 106902600, 106911976, 106925176] 18723 106561846 = some 106925176 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_18787 : CheckedPrefix 18787 107293496 :=
  extend_prefix prefix_through_18755 (show checkRows [106931416, 106950172, 106959356, 106970588, 106976924, 106995356, 107001388, 107019476, 107028856, 107038792, 107047312, 107063356, 107068988, 107087620, 107095124, 107107636, 107115844, 107134616, 107139944, 107154944, 107164328, 107175688, 107184808, 107203288, 107208280, 107224372, 107233762, 107246278, 107255654, 107268710, 107274710, 107293496] 18755 106925176 = some 107293496 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_18819 : CheckedPrefix 18819 107657328 :=
  extend_prefix prefix_through_18787 (show checkRows [107300696, 107313220, 107320732, 107337364, 107343412, 107362204, 107371600, 107380144, 107389216, 107408012, 107413772, 107430852, 107438212, 107450740, 107458228, 107477030, 107483294, 107498334, 107507736, 107520272, 107529672, 107545788, 107550108, 107567460, 107576864, 107589404, 107598380, 107612940, 107618316, 107636496, 107645808, 107657328] 18787 107293496 = some 107657328 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_18851 : CheckedPrefix 18851 108023456 :=
  extend_prefix prefix_through_18819 (show checkRows [107664848, 107681088, 107687360, 107703488, 107712128, 107722128, 107731540, 107750020, 107756284, 107774104, 107780536, 107793088, 107801568, 107819856, 107825904, 107840968, 107849800, 107859304, 107868722, 107887560, 107892552, 107911084, 107920504, 107931904, 107939968, 107955040, 107961304, 107979704, 107988344, 108000584, 108007304, 108023456] 18819 107657328 = some 108023456 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_18883 : CheckedPrefix 18883 108393802 :=
  extend_prefix prefix_through_18851 (show checkRows [108029736, 108047464, 108056024, 108066056, 108075480, 108094056, 108099432, 108118290, 108125330, 108137902, 108147332, 108164732, 108170972, 108182732, 108192164, 108204044, 108213196, 108232064, 108236672, 108255264, 108263328, 108275856, 108285292, 108300292, 108305572, 108323968, 108333406, 108343486, 108350910, 108369474, 108375762, 108393802] 18851 108023456 = some 108393802 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_18915 : CheckedPrefix 18915 108754750 :=
  extend_prefix prefix_through_18883 (show checkRows [108403242, 108413306, 108420866, 108436866, 108443154, 108460578, 108468130, 108480718, 108490162, 108506350, 108512422, 108527534, 108536974, 108549570, 108558150, 108577048, 108581368, 108599768, 108608480, 108621080, 108629912, 108644168, 108650152, 108665704, 108674776, 108686176, 108693376, 108712286, 108718558, 108737470, 108745534, 108754750] 18883 108393802 = some 108754750 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_18947 : CheckedPrefix 18947 109128866 :=
  extend_prefix prefix_through_18915 (show checkRows [108764206, 108783122, 108789422, 108808340, 108815060, 108825044, 108834504, 108853152, 108859056, 108874176, 108883638, 108896238, 108903726, 108921810, 108926850, 108944050, 108953514, 108966134, 108975600, 108988560, 108994848, 109013104, 109022000, 109034296, 109041864, 109058424, 109063224, 109081152, 109090368, 109100448, 109109920, 109128866] 18915 108754750 = some 109128866 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_18979 : CheckedPrefix 18979 109498200 :=
  extend_prefix prefix_through_18947 (show checkRows [109135178, 109151414, 109158974, 109171606, 109180582, 109197802, 109203634, 109217842, 109225954, 109238274, 109247752, 109266710, 109271702, 109290314, 109299278, 109309862, 109318462, 109333630, 109339678, 109357174, 109366654, 109379298, 109385778, 109404378, 109410138, 109429110, 109438366, 109447166, 109456638, 109472898, 109479222, 109498200] 18947 109128866 = some 109498200 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_19011 : CheckedPrefix 19011 109864794 :=
  extend_prefix prefix_through_18979 (show checkRows [109505112, 109516776, 109526266, 109544746, 109550122, 109565306, 109573926, 109586582, 109595782, 109613638, 109618678, 109634950, 109644438, 109656102, 109665598, 109680158, 109686486, 109703646, 109711302, 109723962, 109731162, 109750162, 109756494, 109774854, 109784354, 109792994, 109801058, 109819754, 109825514, 109844522, 109852122, 109864794] 18979 109498200 = some 109864794 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_19043 : CheckedPrefix 19043 110238802 :=
  extend_prefix prefix_through_19011 (show checkRows [109872858, 109891870, 109898206, 109913414, 109922918, 109935590, 109944806, 109957766, 109962822, 109980994, 109990504, 110002408, 110011368, 110026568, 110031968, 110050584, 110059824, 110072508, 110079388, 110098418, 110104178, 110120486, 110129666, 110139602, 110149118, 110168154, 110174130, 110192850, 110198994, 110210514, 110220034, 110238802] 19011 109864794 = some 110238802 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_19075 : CheckedPrefix 19075 110604544 :=
  extend_prefix prefix_through_19043 (show checkRows [110244874, 110258890, 110268218, 110279090, 110288610, 110307174, 110312214, 110331264, 110339904, 110352000, 110360160, 110374848, 110381184, 110397888, 110406672, 110419376, 110426992, 110443288, 110449624, 110466944, 110476472, 110486072, 110495604, 110513820, 110519244, 110538312, 110545936, 110557600, 110567072, 110586144, 110591584, 110604544] 19043 110238802 = some 110604544 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_19107 : CheckedPrefix 19107 110975246 :=
  extend_prefix prefix_through_19075 (show checkRows [110613544, 110626260, 110635798, 110654876, 110659868, 110678948, 110686676, 110699396, 110708180, 110722020, 110728380, 110747466, 110757002, 110767802, 110775018, 110792970, 110799018, 110817738, 110827284, 110836788, 110843988, 110861460, 110867820, 110886580, 110894180, 110906912, 110916462, 110932830, 110939166, 110954446, 110963726, 110975246] 19075 110604544 = some 110975246 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_19139 : CheckedPrefix 19139 111350376 :=
  extend_prefix prefix_through_19107 (show checkRows [110984206, 111003022, 111007054, 111025478, 111035030, 111047174, 111056210, 111071498, 111077762, 111094142, 111102722, 111115466, 111123082, 111142202, 111148574, 111166214, 111174398, 111183998, 111193358, 111211838, 111218206, 111234766, 111242414, 111253334, 111262898, 111280682, 111287054, 111301838, 111310286, 111323042, 111331238, 111350376] 19107 110975246 = some 111350376 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_19171 : CheckedPrefix 19171 111724262 :=
  extend_prefix prefix_through_19139 (show checkRows [111354856, 111373996, 111382988, 111395732, 111405300, 111418404, 111424784, 111443424, 111452996, 111464756, 111472396, 111489796, 111494980, 111513848, 111523208, 111533416, 111542992, 111562148, 111568268, 111583052, 111590700, 111603468, 111611388, 111630550, 111636934, 111652262, 111660254, 111673030, 111682598, 111701078, 111706118, 111724262] 19139 111350376 = some 111724262 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_19203 : CheckedPrefix 19203 112093594 :=
  extend_prefix prefix_through_19171 (show checkRows [111733846, 111743686, 111753272, 111767192, 111773080, 111791980, 111801304, 111814084, 111820612, 111839792, 111845864, 111865046, 111873686, 111883910, 111893270, 111909710, 111915470, 111934010, 111941210, 111954002, 111963594, 111981642, 111987114, 112001034, 112010630, 112023266, 112032506, 112051370, 112056490, 112071610, 112081210, 112093594] 19171 111724262 = some 112093594 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_19235 : CheckedPrefix 19235 112469502 :=
  extend_prefix prefix_through_19203 (show checkRows [112103194, 112117802, 112123562, 112142768, 112151000, 112163096, 112170264, 112189474, 112195874, 112215086, 112223942, 112232582, 112242182, 112259642, 112266046, 112285264, 112292704, 112305136, 112313368, 112332136, 112338472, 112353832, 112363444, 112374196, 112382116, 112397956, 112403076, 112422306, 112431906, 112444722, 112454118, 112469502] 19203 112093594 = some 112469502 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_19267 : CheckedPrefix 19267 112845044 :=
  extend_prefix prefix_through_19235 (show checkRows [112474974, 112494210, 112503828, 112515268, 112522180, 112541080, 112547488, 112563976, 112573000, 112583256, 112592878, 112611094, 112617494, 112636742, 112642742, 112654622, 112664246, 112682006, 112688422, 112703822, 112713006, 112723926, 112733554, 112752812, 112757900, 112774220, 112783850, 112796690, 112804754, 112820162, 112825778, 112845044] 19235 112469502 = some 112845044 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_19299 : CheckedPrefix 19299 113217010 :=
  extend_prefix prefix_through_19267 (show checkRows [112854676, 112867516, 112874876, 112891388, 112897148, 112916420, 112925616, 112935856, 112945216, 112963936, 112969120, 112986904, 112994584, 113007436, 113016736, 113034256, 113040680, 113052776, 113062418, 113075270, 113084910, 113104198, 113109334, 113128334, 113135822, 113148350, 113157110, 113171574, 113177910, 113196346, 113205994, 113217010] 19267 112845044 = some 113217010 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_19331 : CheckedPrefix 19331 113594878 :=
  extend_prefix prefix_through_19299 (show checkRows [113224690, 113243990, 113250422, 113269430, 113278502, 113287142, 113295374, 113314190, 113320622, 113339930, 113347650, 113360130, 113369090, 113384930, 113390978, 113406426, 113415186, 113427698, 113436602, 113455920, 113460144, 113479326, 113488986, 113501082, 113510742, 113526182, 113532622, 113547622, 113557222, 113569318, 113577046, 113594878] 19299 113217010 = some 113594878 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_19363 : CheckedPrefix 19363 113971484 :=
  extend_prefix prefix_through_19331 (show checkRows [113601286, 113620618, 113628898, 113639202, 113648866, 113667826, 113673666, 113692690, 113700418, 113711434, 113720578, 113738442, 113744202, 113759178, 113768266, 113781162, 113789442, 113807022, 113812062, 113830854, 113840134, 113853034, 113862710, 113875814, 113882262, 113900118, 113909796, 113922648, 113929688, 113948012, 113953532, 113971484] 19331 113594878 = some 113971484 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_19395 : CheckedPrefix 19395 114346518 :=
  extend_prefix prefix_through_19363 (show checkRows [113980868, 113991188, 114000428, 114019508, 114025940, 114042536, 114049640, 114061360, 114070656, 114090028, 114096484, 114111484, 114119740, 114132652, 114142340, 114161718, 114166326, 114185706, 114194506, 114204586, 114214274, 114229778, 114236222, 114255608, 114264968, 114277288, 114283912, 114303302, 114309702, 114326502, 114336198, 114346518] 19363 113971484 = some 114346518 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_19427 : CheckedPrefix 19427 114727300 :=
  extend_prefix prefix_through_19395 (show checkRows [114355446, 114370998, 114377238, 114395598, 114403278, 114415710, 114425214, 114444616, 114449656, 114465176, 114474536, 114487472, 114497168, 114515072, 114520240, 114536248, 114545488, 114558412, 114567532, 114581612, 114588076, 114607492, 114615268, 114628212, 114635972, 114655392, 114661296, 114680718, 114690414, 114699054, 114707874, 114727300] 19395 114346518 = some 114727300 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_19459 : CheckedPrefix 19459 115106516 :=
  extend_prefix prefix_through_19427 (show checkRows [114733772, 114753200, 114760592, 114772688, 114780992, 114800424, 114806664, 114820392, 114829800, 114840600, 114850318, 114866974, 114872158, 114891598, 114901318, 114914278, 114923998, 114939550, 114945094, 114964540, 114972220, 114985180, 114992940, 115011972, 115018452, 115035084, 115044604, 115054972, 115064188, 115083644, 115089716, 115106516] 19427 114727300 = some 115106516 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_19491 : CheckedPrefix 19491 115482790 :=
  extend_prefix prefix_through_19459 (show checkRows [115113140, 115125092, 115134524, 115153986, 115160466, 115175058, 115184790, 115195806, 115205166, 115224634, 115229274, 115248744, 115258472, 115271452, 115279084, 115293484, 115299964, 115319440, 115329178, 115341778, 115349554, 115364074, 115370154, 115389636, 115399376, 115409744, 115419486, 115437462, 115442838, 115462326, 115470118, 115482790] 19459 115106516 = some 115482790 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_19523 : CheckedPrefix 19523 115863996 :=
  extend_prefix prefix_through_19491 (show checkRows [115491630, 115510830, 115516986, 115530330, 115540074, 115552746, 115562494, 115579774, 115584574, 115604074, 115612390, 115624150, 115633302, 115648390, 115654890, 115674396, 115684148, 115695284, 115703084, 115722308, 115728788, 115745636, 115754496, 115764896, 115772576, 115791392, 115797896, 115817136, 115824816, 115837776, 115847268, 115863996] 19491 115482790 = some 115863996 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_19555 : CheckedPrefix 19555 116242954 :=
  extend_prefix prefix_through_19523 (show checkRows [115870500, 115884500, 115893500, 115905908, 115915668, 115934808, 115939128, 115958658, 115967874, 115980098, 115989864, 116005488, 116011248, 116027988, 116037756, 116049708, 116057516, 116077056, 116083568, 116103110, 116111462, 116121878, 116131286, 116149046, 116155526, 116174790, 116181830, 116192414, 116201246, 116220798, 116227314, 116242954] 19523 115863996 = some 116242954 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_19587 : CheckedPrefix 19587 116622448 :=
  extend_prefix prefix_through_19555 (show checkRows [116252730, 116265210, 116272770, 116292328, 116297512, 116316412, 116326192, 116339232, 116348736, 116360832, 116367348, 116385748, 116395524, 116407364, 116414708, 116434278, 116439846, 116458062, 116467848, 116477928, 116487712, 116507288, 116513288, 116530064, 116537104, 116549824, 116559614, 116579196, 116585340, 116601004, 116609392, 116622448] 19555 116242954 = some 116622448 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_19619 : CheckedPrefix 19619 117007196 :=
  extend_prefix prefix_through_19587 (show checkRows [116631960, 116650500, 116655716, 116672036, 116681396, 116692556, 116702156, 116717828, 116723988, 116743584, 116753104, 116765800, 116772520, 116790952, 116796892, 116816494, 116825230, 116835678, 116845480, 116862280, 116868328, 116887936, 116895424, 116908492, 116918296, 116936116, 116941708, 116957396, 116967188, 116979236, 116988452, 117007196] 19587 116622448 = some 117007196 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_19651 : CheckedPrefix 19651 117387842 :=
  extend_prefix prefix_through_19619 (show checkRows [117012380, 117029192, 117039002, 117051602, 117060482, 117076082, 117082622, 117101198, 117109598, 117122666, 117129866, 117149138, 117155666, 117174594, 117184410, 117192090, 117201906, 117221202, 117227742, 117246862, 117254702, 117267794, 117275714, 117293834, 117300378, 117316090, 117324370, 117336898, 117346690, 117363490, 117368690, 117387842] 19619 117007196 = some 117387842 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_19683 : CheckedPrefix 19683 117769762 :=
  extend_prefix prefix_through_19651 (show checkRows [117397090, 117410190, 117419670, 117435390, 117440574, 117458434, 117468262, 117481366, 117489222, 117508882, 117515154, 117531690, 117541514, 117551018, 117560850, 117580170, 117586090, 117602986, 117609706, 117622498, 117632330, 117651710, 117658262, 117673982, 117683818, 117695050, 117704888, 117722768, 117727888, 117747568, 117756640, 117769762] 19651 117387842 = some 117769762 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_19715 : CheckedPrefix 19715 118152824 :=
  extend_prefix prefix_through_19683 (show checkRows [117777538, 117792658, 117798802, 117818488, 117827816, 117840940, 117848060, 117864188, 117870740, 117889968, 117899544, 117909144, 117918984, 117938680, 117944224, 117963922, 117971762, 117983642, 117993492, 118010772, 118017332, 118030820, 118040448, 118053584, 118062656, 118082364, 118087548, 118106380, 118114060, 118127200, 118137056, 118152824] 19683 117769762 = some 118152824 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_19747 : CheckedPrefix 19747 118535048 :=
  extend_prefix prefix_through_19715 (show checkRows [118159064, 118178780, 118188638, 118199870, 118207038, 118224318, 118230510, 118248330, 118258190, 118268670, 118277118, 118296844, 118303372, 118322812, 118330700, 118343852, 118353716, 118370624, 118375904, 118391688, 118401552, 118413648, 118423308, 118443046, 118447462, 118466146, 118476016, 118489176, 118499032, 118513352, 118519928, 118535048] 19715 118152824 = some 118535048 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_19779 : CheckedPrefix 19779 118919142 :=
  extend_prefix prefix_through_19747 (show checkRows [118544920, 118557576, 118565376, 118585126, 118591702, 118611454, 118619326, 118629838, 118638798, 118657674, 118664010, 118683768, 118690680, 118701960, 118711560, 118731322, 118737802, 118753114, 118762996, 118774956, 118783404, 118802748, 118808012, 118826604, 118836488, 118848656, 118858542, 118871982, 118878510, 118898286, 118906686, 118919142] 19747 118535048 = some 118919142 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_19811 : CheckedPrefix 19811 119306074 :=
  extend_prefix prefix_through_19779 (show checkRows [118926534, 118946034, 118951650, 118971090, 118980978, 118991522, 119000642, 119019962, 119026106, 119041466, 119049378, 119062554, 119072442, 119092234, 119098830, 119114094, 119122494, 119135690, 119145050, 119163314, 119168114, 119187914, 119197814, 119208374, 119218274, 119233122, 119239722, 119258818, 119268706, 119281306, 119288074, 119306074] 19779 118919142 = some 119306074 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_19843 : CheckedPrefix 19843 119694548 :=
  extend_prefix prefix_through_19811 (show checkRows [119312122, 119331934, 119341840, 119352400, 119362304, 119378288, 119384876, 119404694, 119412614, 119425826, 119434146, 119453466, 119459034, 119473434, 119482894, 119496106, 119506018, 119525518, 119530798, 119547790, 119557294, 119569294, 119578954, 119594818, 119600866, 119620382, 119628158, 119640574, 119648254, 119668094, 119674706, 119694548] 19811 119306074 = some 119694548 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_19875 : CheckedPrefix 19875 120075122 :=
  extend_prefix prefix_through_19843 (show checkRows [119703348, 119712420, 119722342, 119741878, 119748486, 119767450, 119775370, 119787562, 119796058, 119815910, 119822522, 119836202, 119845418, 119858654, 119868582, 119885598, 119890878, 119910738, 119920668, 119933904, 119943024, 119958256, 119963296, 119983162, 119993094, 120005910, 120013854, 120033054, 120039390, 120055326, 120064722, 120075122] 19843 119694548 = some 120075122 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_19907 : CheckedPrefix 19907 120465828 :=
  extend_prefix prefix_through_19875 (show checkRows [120085058, 120101618, 120108242, 120127826, 120134546, 120147518, 120157458, 120176946, 120183570, 120198930, 120208650, 120220002, 120228962, 120248850, 120253458, 120273348, 120283292, 120295820, 120304052, 120319188, 120325812, 120345412, 120355360, 120367240, 120375160, 120392212, 120398572, 120416932, 120426852, 120437460, 120447108, 120465828] 19875 120075122 = some 120465828 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_19939 : CheckedPrefix 19939 120856326 :=
  extend_prefix prefix_through_19907 (show checkRows [120471444, 120490848, 120498048, 120511320, 120520680, 120540592, 120547228, 120560860, 120570028, 120583300, 120592804, 120612722, 120617970, 120636070, 120644602, 120657370, 120666714, 120682634, 120689114, 120709040, 120718608, 120728976, 120736944, 120755808, 120761808, 120781068, 120791034, 120801642, 120810090, 120830026, 120836670, 120856326] 19907 120465828 = some 120856326 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_19971 : CheckedPrefix 19971 121238396 :=
  extend_prefix prefix_through_19939 (show checkRows [120864294, 120876262, 120885310, 120900430, 120907054, 120923006, 120932978, 120945938, 120955910, 120975858, 120980178, 120999778, 121009186, 121022470, 121031530, 121046218, 121052866, 121069966, 121079342, 121092646, 121100614, 121120574, 121127222, 121147184, 121155104, 121164784, 121174552, 121193992, 121200136, 121219036, 121227020, 121238396] 19939 120856326 = some 121238396 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_20003 : CheckedPrefix 20003 121632860 :=
  extend_prefix prefix_through_19971 (show checkRows [121248380, 121268352, 121275008, 121289728, 121298768, 121312084, 121320640, 121340618, 121345802, 121363274, 121373066, 121386386, 121396370, 121410050, 121416710, 121433870, 121443302, 121456622, 121464614, 121484604, 121489980, 121509972, 121519188, 121529268, 121539264, 121559260, 121565260, 121582396, 121590396, 121603388, 121613180, 121632860] 19971 121238396 = some 121632860 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_20035 : CheckedPrefix 20035 122018598 :=
  extend_prefix prefix_through_20003 (show checkRows [121639524, 121655524, 121664092, 121675756, 121685356, 121702316, 121707244, 121727254, 121737258, 121748682, 121758688, 121774696, 121781320, 121800760, 121810768, 121824112, 121829872, 121849892, 121856332, 121876354, 121886362, 121896922, 121905562, 121922722, 121929394, 121949422, 121957430, 121969550, 121979534, 121996958, 122002574, 122018598] 20003 121632860 = some 122018598 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_20067 : CheckedPrefix 20067 122408196 :=
  extend_prefix prefix_through_20035 (show checkRows [122028614, 122041970, 122051714, 122071034, 122076346, 122093482, 122102582, 122115062, 122125082, 122140202, 122146346, 122166392, 122174936, 122187896, 122195896, 122215946, 122222618, 122240838, 122250558, 122259678, 122269182, 122288562, 122295246, 122313750, 122321174, 122334530, 122343122, 122363184, 122368944, 122384992, 122394820, 122408196] 20035 122018598 = some 122408196 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_20099 : CheckedPrefix 20099 122800596 :=
  extend_prefix prefix_through_20067 (show checkRows [122417828, 122434388, 122439716, 122459786, 122469002, 122482382, 122492418, 122506818, 122512530, 122531410, 122541448, 122554120, 122562120, 122581692, 122588384, 122604584, 122614624, 122624416, 122633436, 122653092, 122659572, 122679660, 122686380, 122699340, 122709384, 122729124, 122735396, 122751468, 122761452, 122771532, 122780796, 122800596] 20067 122408196 = some 122800596 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_20131 : CheckedPrefix 20131 123192796 :=
  extend_prefix prefix_through_20099 (show checkRows [122805876, 122825976, 122835084, 122848484, 122857076, 122873156, 122879852, 122899958, 122909078, 122922482, 122930522, 122945498, 122952186, 122972298, 122982154, 122992810, 123002562, 123022678, 123028414, 123045814, 123053846, 123066518, 123076578, 123096700, 123102748, 123115948, 123125636, 123139052, 123148268, 123168396, 123173196, 123192796] 20099 122800596 = some 123192796 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_20163 : CheckedPrefix 20163 123582840 :=
  extend_prefix prefix_through_20131 (show checkRows [123201412, 123214828, 123224894, 123240998, 123247702, 123266278, 123276346, 123287770, 123295258, 123313558, 123320254, 123340396, 123350460, 123360444, 123369072, 123389218, 123395554, 123415702, 123422902, 123436330, 123445450, 123462718, 123469434, 123484890, 123494966, 123508402, 123518480, 123537560, 123542168, 123562328, 123571800, 123582840] 20131 123192796 = some 123582840 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_20195 : CheckedPrefix 20195 123975456 :=
  extend_prefix prefix_through_20163 (show checkRows [123592780, 123608332, 123615052, 123631684, 123641764, 123655048, 123663112, 123682384, 123688944, 123709116, 123716916, 123727636, 123736852, 123757028, 123763292, 123782268, 123790332, 123801492, 123811582, 123831764, 123838260, 123852900, 123862992, 123876444, 123885012, 123903636, 123909012, 123928812, 123938892, 123951996, 123961632, 123975456] 20163 123582840 = some 123975456 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_20227 : CheckedPrefix 20227 124370948 :=
  extend_prefix prefix_through_20195 (show checkRows [123981216, 124000332, 124010430, 124023894, 124031894, 124052094, 124057278, 124077166, 124087266, 124098018, 124108120, 124126380, 124133100, 124150416, 124158144, 124171616, 124181336, 124199256, 124205988, 124220868, 124229076, 124241924, 124251104, 124271322, 124276698, 124296570, 124306680, 124318128, 124328112, 124344272, 124351012, 124370948] 20195 123975456 = some 124370948 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_20259 : CheckedPrefix 20259 124760938 :=
  extend_prefix prefix_through_20227 (show checkRows [124380260, 124392500, 124399028, 124419258, 124425978, 124446210, 124456110, 124466190, 124476306, 124493358, 124500102, 124519758, 124526798, 124539182, 124548926, 124568486, 124574246, 124590438, 124600318, 124612990, 124623110, 124643358, 124648758, 124664478, 124674318, 124687422, 124696062, 124712262, 124718982, 124738762, 124747438, 124760938] 20227 124370948 = some 124760938 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_20291 : CheckedPrefix 20291 125160522 :=
  extend_prefix prefix_through_20259 (show checkRows [124769034, 124789294, 124795414, 124814774, 124824246, 124833462, 124843594, 124862290, 124869034, 124889302, 124897406, 124910398, 124919038, 124936318, 124942798, 124958998, 124968790, 124982290, 124992428, 125009804, 125014796, 125033868, 125044008, 125057528, 125066728, 125082952, 125088496, 125108782, 125118894, 125132418, 125140530, 125160522] 20259 124760938 = some 125160522 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_20323 : CheckedPrefix 20323 125552536 :=
  extend_prefix prefix_through_20291 (show checkRows [125166858, 125182842, 125192778, 125202378, 125212122, 125232418, 125238754, 125258618, 125265338, 125278538, 125288688, 125308656, 125315280, 125330880, 125339280, 125350872, 125361024, 125380428, 125385836, 125405060, 125415212, 125428172, 125436872, 125452104, 125458872, 125477332, 125487490, 125499970, 125508034, 125525446, 125532214, 125552536] 20291 125160522 = some 125552536 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_20355 : CheckedPrefix 20355 125945974 :=
  extend_prefix prefix_through_20323 (show checkRows [125562696, 125573496, 125583658, 125603984, 125609264, 125628864, 125636496, 125649996, 125658444, 125678776, 125685552, 125699328, 125708928, 125722484, 125732652, 125750712, 125756088, 125776428, 125785140, 125798700, 125808868, 125823844, 125830624, 125850970, 125861142, 125871510, 125878710, 125898582, 125905238, 125925590, 125935766, 125945974] 20323 125552536 = some 125945974 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_20387 : CheckedPrefix 20387 126343492 :=
  extend_prefix prefix_through_20355 (show checkRows [125954686, 125975042, 125981090, 126001448, 126009576, 126021896, 126032076, 126049524, 126056308, 126072596, 126082164, 126095124, 126104628, 126124996, 126129604, 126148396, 126157636, 126171216, 126181176, 126197376, 126204144, 126220944, 126230668, 126244252, 126252396, 126272460, 126279012, 126296292, 126304356, 126315156, 126325348, 126343492] 20355 125945974 = some 126343492 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_20419 : CheckedPrefix 20419 126743418 :=
  extend_prefix prefix_through_20387 (show checkRows [126350284, 126370672, 126378824, 126390464, 126400656, 126421048, 126427168, 126443480, 126453676, 126466204, 126474484, 126494882, 126500002, 126519494, 126529594, 126543190, 126553390, 126565870, 126572278, 126592684, 126602884, 126616488, 126623976, 126644386, 126650218, 126670346, 126680322, 126691202, 126700162, 126719362, 126725922, 126743418] 20387 126343492 = some 126743418 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_20451 : CheckedPrefix 20451 127135366 :=
  extend_prefix prefix_through_20419 (show checkRows [126751578, 126765186, 126775396, 126794236, 126800572, 126815692, 126824440, 126836800, 126847012, 126866752, 126872176, 126892606, 126902814, 126914406, 126924006, 126939846, 126946086, 126966226, 126975506, 126989114, 126996026, 127016466, 127023278, 127043720, 127053368, 127063672, 127073894, 127090526, 127097246, 127114406, 127122566, 127135366] 20419 126743418 = some 127135366 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_20483 : CheckedPrefix 20483 127540558 :=
  extend_prefix prefix_through_20451 (show checkRows [127145590, 127165750, 127171582, 127187942, 127198166, 127211798, 127221782, 127241702, 127246502, 127263350, 127272782, 127285670, 127295894, 127312262, 127319066, 127339226, 127347290, 127360934, 127368678, 127387278, 127394094, 127414162, 127424018, 127432658, 127442894, 127463370, 127470194, 127490672, 127498864, 127512516, 127520076, 127540558] 20451 127135366 = some 127540558 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_20515 : CheckedPrefix 20515 127935696 :=
  extend_prefix prefix_through_20483 (show checkRows [127547374, 127562734, 127572976, 127586632, 127596040, 127613596, 127619052, 127638852, 127648788, 127660668, 127670914, 127687306, 127693066, 127713262, 127723198, 127736862, 127744862, 127762574, 127768910, 127785710, 127794990, 127805918, 127816170, 127836676, 127843508, 127864016, 127871024, 127884128, 127894368, 127914528, 127920816, 127935696] 20483 127540558 = some 127935696 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_20547 : CheckedPrefix 20547 128332416 :=
  extend_prefix prefix_through_20515 (show checkRows [127945464, 127957176, 127967434, 127986474, 127991658, 128012178, 128022078, 128035758, 128044542, 128060942, 128067142, 128086078, 128096334, 128110014, 128118222, 128135778, 128142274, 128162806, 128173072, 128183728, 128193328, 128211988, 128217820, 128236036, 128243524, 128256804, 128267074, 128287616, 128294400, 128308464, 128318736, 128332416] 20515 127935696 = some 128332416 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_20579 : CheckedPrefix 20579 128737800 :=
  extend_prefix prefix_through_20547 (show checkRows [128341736, 128362284, 128367724, 128388274, 128397058, 128408578, 128418574, 128435014, 128441854, 128462014, 128471734, 128482294, 128490486, 128510310, 128516822, 128537384, 128547368, 128558312, 128566376, 128586656, 128593504, 128613700, 128620740, 128634452, 128644388, 128662016, 128668820, 128685260, 128695532, 128708528, 128718816, 128737800] 20547 128332416 = some 128737800 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_20611 : CheckedPrefix 20611 129138002 :=
  extend_prefix prefix_through_20579 (show checkRows [128742504, 128761204, 128771204, 128784920, 128794760, 128810424, 128817048, 128833560, 128843852, 128857576, 128865416, 128885600, 128891360, 128911952, 128920772, 128931748, 128941468, 128961544, 128968408, 128989006, 128997166, 129008830, 129019130, 129037850, 129044250, 129059418, 129069720, 129083456, 129091904, 129111920, 129117392, 129138002] 20579 128737800 = some 129138002 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_20643 : CheckedPrefix 20643 129537146 :=
  extend_prefix prefix_through_20611 (show checkRows [129148306, 129162046, 129171406, 129184366, 129191230, 129211406, 129220766, 129233870, 129242110, 129261502, 129267382, 129287462, 129297766, 129307766, 129318078, 129338704, 129345544, 129363184, 129371432, 129383576, 129393888, 129414036, 129420516, 129437020, 129444940, 129458692, 129468388, 129489026, 129494402, 129515042, 129525362, 129537146] 20611 129138002 = some 129537146 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_20675 : CheckedPrefix 20675 129939706 :=
  extend_prefix prefix_through_20643 (show checkRows [129546650, 129563162, 129569642, 129588402, 129598258, 129612022, 129618982, 129639334, 129646214, 129665762, 129675618, 129685986, 129696306, 129712578, 129718818, 129739122, 129747378, 129760818, 129771148, 129791810, 129797570, 129814098, 129824430, 129838042, 129848374, 129867154, 129872146, 129889858, 129899074, 129912850, 129923186, 129939706] 20643 129537146 = some 129939706 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_20707 : CheckedPrefix 20707 130342518 :=
  extend_prefix prefix_through_20675 (show checkRows [129946594, 129965074, 129973894, 129987334, 129994694, 130015374, 130022250, 130040394, 130050734, 130060142, 130070484, 130090884, 130097764, 130117220, 130125492, 130137372, 130146228, 130166920, 130173816, 130190368, 130199872, 130213668, 130223808, 130241544, 130246824, 130267236, 130276636, 130290100, 130300436, 130316436, 130321812, 130342518] 20675 129939706 = some 130342518 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_20739 : CheckedPrefix 20739 130742786 :=
  extend_prefix prefix_through_20707 (show checkRows [130352478, 130365006, 130372782, 130393206, 130400102, 130416182, 130426538, 130437578, 130447934, 130468650, 130475550, 130496268, 130503180, 130516992, 130526544, 130544848, 130551088, 130567648, 130577728, 130589320, 130599680, 130619300, 130624820, 130645550, 130655630, 130669450, 130678330, 130691770, 130698682, 130719098, 130729466, 130742786] 20707 130342518 = some 130742786 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_20771 : CheckedPrefix 20771 131149462 :=
  extend_prefix prefix_through_20739 (show checkRows [130750466, 130768238, 130775150, 130795892, 130806260, 130817300, 130826100, 130846846, 130852030, 130872778, 130880978, 130894810, 130905178, 130925930, 130932842, 130947050, 130957426, 130968946, 130979122, 130999880, 131005384, 131024536, 131033428, 131047252, 131057220, 131073828, 131080748, 131100404, 131109684, 131120772, 131128692, 131149462] 20739 130742786 = some 131149462 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_20803 : CheckedPrefix 20803 131555194 :=
  extend_prefix prefix_through_20771 (show checkRows [131156374, 131177146, 131185978, 131197018, 131205754, 131226190, 131233114, 131251994, 131260298, 131274146, 131284536, 131302344, 131309256, 131325880, 131335708, 131348188, 131358580, 131379368, 131383688, 131403240, 131413096, 131426424, 131436504, 131453136, 131460064, 131477884, 131488282, 131502142, 131509822, 131527822, 131534754, 131555194] 20771 131149462 = some 131555194 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_20835 : CheckedPrefix 20835 131955328 :=
  extend_prefix prefix_through_20803 (show checkRows [131564098, 131574466, 131584666, 131605472, 131612000, 131632808, 131641128, 131653008, 131662248, 131681448, 131688384, 131704224, 131714624, 131728448, 131737364, 131757884, 131763420, 131783752, 131793776, 131806376, 131816168, 131829608, 131835944, 131856360, 131866440, 131879960, 131888288, 131908520, 131914280, 131934780, 131944240, 131955328] 20803 131555194 = some 131955328 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_20867 : CheckedPrefix 20867 132362162 :=
  extend_prefix prefix_through_20835 (show checkRows [131965744, 131986204, 131992804, 132009220, 132017540, 132031432, 132041224, 132060952, 132067864, 132082984, 132091912, 132105808, 132116224, 132137072, 132142592, 132162696, 132172296, 132184176, 132194602, 132210730, 132216970, 132237826, 132248254, 132261310, 132268414, 132288346, 132294826, 132314986, 132325354, 132335530, 132345962, 132362162] 20835 131955328 = some 132362162 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_20899 : CheckedPrefix 20899 132773444 :=
  extend_prefix prefix_through_20867 (show checkRows [132368786, 132389106, 132397450, 132411346, 132421778, 132442650, 132448530, 132465130, 132474922, 132488838, 132497478, 132518356, 132523732, 132540580, 132550772, 132564692, 132574636, 132591340, 132598184, 132619070, 132627998, 132640598, 132648950, 132668222, 132675182, 132694830, 132704910, 132714414, 132724846, 132745742, 132752546, 132773444] 20867 132362162 = some 132773444 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_20931 : CheckedPrefix 20931 133174886 :=
  extend_prefix prefix_through_20899 (show checkRows [132780644, 132794576, 132803528, 132824430, 132830766, 132846894, 132857346, 132870546, 132880998, 132898134, 132903254, 132922254, 132932702, 132946642, 132957098, 132973290, 132979194, 132998490, 133008948, 133022124, 133030476, 133051396, 133057716, 133075356, 133085816, 133096616, 133107078, 133126758, 133133670, 133154598, 133160934, 133174886] 20899 132773444 = some 133174886 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_20963 : CheckedPrefix 20963 133587434 :=
  extend_prefix prefix_through_20931 (show checkRows [133185350, 133204270, 133211242, 133227466, 133237930, 133249882, 133259458, 133280396, 133285964, 133306376, 133316528, 133329344, 133337024, 133353264, 133360244, 133381190, 133391662, 133405626, 133413986, 133431266, 133438178, 133458198, 133468674, 133478754, 133488114, 133507950, 133513926, 133534884, 133543204, 133556260, 133566472, 133587434] 20931 133174886 = some 133587434 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_20995 : CheckedPrefix 20995 133990442 :=
  extend_prefix prefix_through_20963 (show checkRows [133594418, 133608770, 133618290, 133631730, 133642210, 133661554, 133667122, 133687714, 133696618, 133710598, 133721084, 133737844, 133744180, 133763240, 133773096, 133784760, 133793144, 133814124, 133820556, 133841538, 133851618, 133862802, 133871790, 133892070, 133898310, 133919010, 133927402, 133941394, 133951634, 133969622, 133976618, 133990442] 20963 133587434 = some 133990442 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_21027 : CheckedPrefix 21027 134399958 :=
  extend_prefix prefix_through_20995 (show checkRows [134000522, 134014514, 134025012, 134043052, 134047852, 134068852, 134079352, 134093352, 134103560, 134120360, 134127344, 134145344, 134154944, 134168560, 134176160, 134197170, 134203698, 134224710, 134233134, 134244318, 134254398, 134275414, 134282134, 134303152, 134311552, 134321632, 134331664, 134352686, 134359598, 134375838, 134386350, 134399958] 20995 133990442 = some 134399958 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_21059 : CheckedPrefix 21059 134813014 :=
  extend_prefix prefix_through_21027 (show checkRows [134408958, 134428734, 134434334, 134455364, 134464884, 134477844, 134487540, 134501940, 134508948, 134529684, 134539980, 134554004, 134562388, 134582980, 134588956, 134608076, 134618596, 134629156, 134639044, 134658460, 134665468, 134682748, 134691148, 134705176, 134715112, 134735560, 134741720, 134758560, 134767392, 134781428, 134791956, 134813014] 21027 134399958 = some 134813014 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_21091 : CheckedPrefix 21091 135220730 :=
  extend_prefix prefix_through_21059 (show checkRows [134818198, 134839258, 134849788, 134860924, 134871452, 134886732, 134893752, 134914818, 134924850, 134938890, 134945946, 134965890, 134972898, 134992338, 135002578, 135013778, 135023338, 135041398, 135048418, 135069194, 135076874, 135090926, 135101258, 135121586, 135127586, 135144450, 135154170, 135166770, 135177298, 135198386, 135203570, 135220730] 21059 134813014 = some 135220730 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_21123 : CheckedPrefix 21123 135630718 :=
  extend_prefix prefix_through_21091 (show checkRows [135231274, 135245002, 135255298, 135272170, 135279178, 135298762, 135306922, 135319882, 135328282, 135349382, 135356414, 135377022, 135387566, 135397070, 135407390, 135428496, 135435528, 135453528, 135461968, 135475528, 135483592, 135504172, 135510508, 135526828, 135537384, 135551460, 135562018, 135580078, 135585198, 135606318, 135616642, 135630718] 21091 135220730 = some 135630718 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_21155 : CheckedPrefix 21155 136041396 :=
  extend_prefix prefix_through_21123 (show checkRows [135641278, 135656878, 135662902, 135683422, 135693358, 135707442, 135715890, 135733810, 135740842, 135758950, 135769516, 135780780, 135791340, 135811536, 135818016, 135839154, 135846354, 135859962, 135869262, 135890404, 135897444, 135914356, 135924724, 135935956, 135945876, 135967024, 135972544, 135992056, 136002616, 136015416, 136024476, 136041396] 21123 135630718 = some 136041396 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_21187 : CheckedPrefix 21187 136456190 :=
  extend_prefix prefix_through_21155 (show checkRows [136048116, 136069272, 136079632, 136093732, 136101828, 136119960, 136127012, 136148174, 136156814, 136167310, 136177318, 136198078, 136204126, 136225294, 136233358, 136247470, 136257766, 136278226, 136285282, 136298482, 136309066, 136322026, 136332614, 136353792, 136359424, 136380188, 136388636, 136402100, 136412660, 136428644, 136435004, 136456190] 21155 136041396 = some 136456190 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_21219 : CheckedPrefix 21219 136864746 :=
  extend_prefix prefix_through_21187 (show checkRows [136466782, 136478878, 136486654, 136507844, 136514900, 136536092, 136546688, 136557920, 136566992, 136585392, 136592456, 136611272, 136619592, 136633272, 136643872, 136660576, 136667056, 136684016, 136694136, 136708272, 136717872, 136738788, 136743588, 136764798, 136775402, 136789538, 136800144, 136817112, 136823256, 136841400, 136851906, 136864746] 21187 136456190 = some 136864746 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_21251 : CheckedPrefix 21251 137281446 :=
  extend_prefix prefix_through_21219 (show checkRows [136873226, 136894446, 136901466, 136921554, 136930626, 136941906, 136952518, 136973744, 136980464, 136998944, 137006624, 137018720, 137029328, 137049296, 137056372, 137072692, 137083308, 137097464, 137106104, 137126960, 137132528, 137151828, 137160900, 137174724, 137185028, 137199572, 137206652, 137227898, 137238394, 137252542, 137260542, 137281446] 21219 136864746 = some 137281446 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_21283 : CheckedPrefix 21283 137696514 :=
  extend_prefix prefix_through_21251 (show checkRows [137286726, 137307526, 137318152, 137328520, 137339144, 137359640, 137366720, 137384936, 137393432, 137406824, 137417454, 137436774, 137443846, 137460854, 137469674, 137482922, 137492714, 137513982, 137519646, 137540590, 137551222, 137563366, 137573026, 137588866, 137595922, 137617198, 137627836, 137641596, 137648508, 137668140, 137675232, 137696514] 21251 137281446 = some 137696514 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_21315 : CheckedPrefix 21315 138103916 :=
  extend_prefix prefix_through_21283 (show checkRows [137706498, 137716578, 137726826, 137745066, 137752154, 137773034, 137781546, 137795346, 137805990, 137826978, 137832594, 137849626, 137859306, 137872986, 137883150, 137902986, 137908586, 137925674, 137936324, 137950472, 137961120, 137978160, 137985024, 138002784, 138011904, 138026108, 138034628, 138055628, 138062540, 138083852, 138094508, 138103916] 21283 137696514 = some 138103916 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_21347 : CheckedPrefix 21347 138524822 :=
  extend_prefix prefix_through_21315 (show checkRows [138114428, 138135744, 138141504, 138162822, 138170502, 138183966, 138193098, 138214420, 138221524, 138238564, 138249226, 138263442, 138273522, 138290082, 138295698, 138316690, 138327354, 138340458, 138351124, 138367124, 138373172, 138393368, 138403764, 138417984, 138425664, 138447004, 138454116, 138472404, 138482260, 138493636, 138503476, 138524822] 21315 138103916 = some 138524822 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_21379 : CheckedPrefix 21379 138939630 :=
  extend_prefix prefix_through_21347 (show checkRows [138531926, 138552662, 138559862, 138572782, 138582766, 138603826, 138610942, 138628022, 138638102, 138650198, 138660638, 138679358, 138684990, 138705790, 138715490, 138729730, 138738802, 138755890, 138763006, 138783422, 138794102, 138807478, 138816022, 138833662, 138840190, 138858670, 138869356, 138880156, 138890780, 138912156, 138918252, 138939630] 21347 138524822 = some 138939630 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_21411 : CheckedPrefix 21411 139354482 :=
  extend_prefix prefix_through_21379 (show checkRows [138948174, 138962426, 138973116, 138994498, 139000978, 139014226, 139024018, 139038274, 139048966, 139069990, 139075270, 139096660, 139105780, 139120036, 139130152, 139145672, 139152800, 139174196, 139184060, 139196276, 139204756, 139226156, 139232876, 139253004, 139263704, 139275112, 139283392, 139304798, 139311902, 139332962, 139341522, 139354482] 21379 138939630 = some 139354482 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_21443 : CheckedPrefix 21443 139772582 :=
  extend_prefix prefix_through_21411 (show checkRows [139364882, 139381514, 139388402, 139405530, 139416234, 139428994, 139439702, 139461120, 139465728, 139486428, 139497138, 139510962, 139520754, 139537874, 139545014, 139563374, 139573094, 139587374, 139595942, 139616606, 139623230, 139644662, 139653842, 139665266, 139675474, 139693906, 139701034, 139720514, 139728962, 139741202, 139751702, 139772582] 21411 139354482 = some 139772582 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_21475 : CheckedPrefix 21475 140188618 :=
  extend_prefix prefix_through_21443 (show checkRows [139779726, 139796878, 139807600, 139821892, 139831060, 139852180, 139856980, 139877284, 139887604, 139901904, 139911984, 139926672, 139933776, 139954692, 139965420, 139979060, 139987124, 140006624, 140012672, 140032328, 140043056, 140054288, 140065020, 140086486, 140093638, 140112034, 140120098, 140133538, 140143138, 140164306, 140171458, 140188618] 21443 139772582 = some 140188618 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_21507 : CheckedPrefix 21507 140604436 :=
  extend_prefix prefix_through_21475 (show checkRows [140196970, 140211286, 140222024, 140243000, 140248696, 140270176, 140280428, 140291228, 140301628, 140318812, 140325972, 140347458, 140357442, 140369538, 140376882, 140398372, 140405500, 140426992, 140436752, 140448208, 140458952, 140476664, 140483828, 140505326, 140513726, 140528054, 140537966, 140559468, 140565612, 140579692, 140590444, 140604436] 21475 140188618 = some 140604436 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_21539 : CheckedPrefix 21539 141026330 :=
  extend_prefix prefix_through_21507 (show checkRows [140614588, 140635804, 140641516, 140659912, 140670664, 140684664, 140695044, 140710884, 140717364, 140738880, 140747616, 140761944, 140770520, 140792040, 140798760, 140820282, 140831042, 140840642, 140851130, 140869490, 140875826, 140897354, 140905962, 140920314, 140929530, 140950650, 140957562, 140974266, 140985018, 140999370, 141009050, 141026330] 21507 140604436 = some 141026330 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_21571 : CheckedPrefix 21571 141446416 :=
  extend_prefix prefix_through_21539 (show checkRows [141032058, 141051930, 141062700, 141076644, 141087412, 141103972, 141109804, 141130580, 141141352, 141154392, 141162992, 141183584, 141190752, 141209220, 141219156, 141230628, 141240740, 141262296, 141269480, 141291038, 141297758, 141312130, 141322910, 141344472, 141351648, 141367920, 141378400, 141389632, 141400384, 141421952, 141427696, 141446416] 21539 141026330 = some 141446416 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_21603 : CheckedPrefix 21603 141865522 :=
  extend_prefix prefix_through_21571 (show checkRows [141457200, 141470448, 141479160, 141496400, 141503120, 141524696, 141535484, 141549868, 141557740, 141576232, 141582712, 141603992, 141614072, 141625576, 141636076, 141657662, 141663806, 141685394, 141693458, 141707846, 141718638, 141736638, 141743598, 141758382, 141769178, 141782906, 141793704, 141815302, 141821062, 141842662, 141851914, 141865522] 21571 141446416 = some 141865522 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_21635 : CheckedPrefix 21635 142287896 :=
  extend_prefix prefix_through_21603 (show checkRows [141875322, 141891898, 141898522, 141917722, 141928090, 141940438, 141949078, 141970688, 141977888, 141999500, 142010100, 142020500, 142029716, 142051332, 142058532, 142078476, 142086572, 142100984, 142111208, 142129736, 142136392, 142153592, 142163412, 142177668, 142188480, 142209564, 142214460, 142235772, 142245756, 142260176, 142270592, 142287896] 21603 141865522 = some 142287896 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_21667 : CheckedPrefix 21667 142707600 :=
  extend_prefix prefix_through_21635 (show checkRows [142295096, 142311896, 142322336, 142336760, 142345400, 142364408, 142371620, 142392300, 142401564, 142411932, 142422540, 142444186, 142450586, 142472234, 142480874, 142493234, 142504058, 142525286, 142532486, 142549286, 142560110, 142574546, 142582610, 142602190, 142607662, 142629322, 142640152, 142653928, 142664744, 142679576, 142686440, 142707600] 21635 142287896 = some 142707600 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_21699 : CheckedPrefix 21699 143127568 :=
  extend_prefix prefix_through_21667 (show checkRows [142718432, 142732352, 142740192, 142760184, 142766232, 142787904, 142798740, 142809620, 142820456, 142841672, 142848896, 142866392, 142875032, 142887992, 142898504, 142920186, 142926810, 142944154, 142953442, 142967898, 142978738, 142998978, 143004738, 143026122, 143035082, 143047466, 143058312, 143075664, 143082832, 143102848, 143113108, 143127568] 21667 142707600 = some 143127568 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_21731 : CheckedPrefix 21731 143551296 :=
  extend_prefix prefix_through_21699 (show checkRows [143134768, 143156468, 143163700, 143183420, 143194268, 143205836, 143216688, 143235252, 143242380, 143262796, 143270764, 143285236, 143295444, 143317156, 143322676, 143339476, 143350036, 143363644, 143374502, 143395598, 143401358, 143419166, 143430026, 143443370, 143454230, 143469830, 143476550, 143498276, 143507492, 143521976, 143530296, 143551296] 21699 143127568 = some 143551296 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_21763 : CheckedPrefix 21763 143974954 :=
  extend_prefix prefix_through_21731 (show checkRows [143558536, 143579956, 143590822, 143600326, 143608966, 143630702, 143637946, 143659684, 143668372, 143682864, 143692176, 143712624, 143719824, 143737216, 143747876, 143761036, 143771908, 143789044, 143794644, 143816394, 143827266, 143841762, 143852418, 143868834, 143874882, 143896638, 143905878, 143920382, 143928574, 143949826, 143956306, 143974954] 21731 143551296 = some 143974954 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_21795 : CheckedPrefix 21795 144393666 :=
  extend_prefix prefix_through_21763 (show checkRows [143985834, 143997434, 144008316, 144030082, 144037330, 144057110, 144064550, 144078470, 144089354, 144111126, 144117966, 144133806, 144144686, 144156206, 144167094, 144188094, 144193374, 144214186, 144225076, 144239220, 144248532, 144265956, 144273216, 144295002, 144305034, 144319506, 144328218, 144345138, 144352370, 144371810, 144382050, 144393666] 21763 143974954 = some 144393666 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_21827 : CheckedPrefix 21827 144823168 :=
  extend_prefix prefix_through_21795 (show checkRows [144404562, 144425982, 144432174, 144453972, 144462612, 144475716, 144485616, 144507418, 144514282, 144529066, 144539968, 144554500, 144564804, 144586308, 144592116, 144612628, 144621268, 144634468, 144644524, 144661972, 144669172, 144690988, 144701896, 144714352, 144723072, 144744892, 144752164, 144773692, 144783292, 144794812, 144804160, 144823168] 21795 144393666 = some 144823168 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_21859 : CheckedPrefix 21859 145249854 :=
  extend_prefix prefix_through_21827 (show checkRows [144829952, 144851436, 144859788, 144873540, 144884452, 144903160, 144910432, 144926272, 144936880, 144950880, 144961560, 144983398, 144988006, 145009846, 145020538, 145035082, 145045666, 145062050, 145068650, 145087370, 145098290, 145112854, 145120774, 145142624, 145149896, 145169576, 145178900, 145189940, 145200852, 145220712, 145227996, 145249854] 21827 144823168 = some 145249854 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_21891 : CheckedPrefix 21891 145671104 :=
  extend_prefix prefix_through_21859 (show checkRows [145258590, 145271046, 145281318, 145303180, 145310460, 145327948, 145337692, 145351804, 145360204, 145380904, 145386736, 145408606, 145419534, 145433438, 145444374, 145459374, 145466662, 145488242, 145499180, 145510700, 145519436, 145541316, 145547556, 145569084, 145580024, 145591688, 145602248, 145623584, 145630496, 145648592, 145656512, 145671104] 21859 145249854 = some 145671104 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_21923 : CheckedPrefix 21923 146100854 :=
  extend_prefix prefix_through_21891 (show checkRows [145681184, 145703076, 145710116, 145726916, 145735364, 145749944, 145760892, 145782372, 145788132, 145807932, 145818604, 145831036, 145841692, 145857820, 145865116, 145885852, 145896804, 145911060, 145918548, 145940458, 145947018, 145967626, 145978582, 145990246, 146001202, 146019202, 146025922, 146046866, 146055570, 146070182, 146080934, 146100854] 21891 145671104 = some 146100854 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_21955 : CheckedPrefix 21955 146526764 :=
  extend_prefix prefix_through_21923 (show checkRows [146106902, 146124422, 146134790, 146149406, 146160366, 146182294, 146187670, 146204950, 146215914, 146230530, 146240490, 146257450, 146264746, 146286682, 146296078, 146310358, 146319126, 146340438, 146347302, 146369244, 146379324, 146387964, 146398936, 146419576, 146426536, 146447972, 146456732, 146471312, 146480720, 146501888, 146509204, 146526764] 21923 146100854 = some 146526764 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_21987 : CheckedPrefix 21987 146948892 :=
  extend_prefix prefix_through_21955 (show checkRows [146536724, 146550212, 146561190, 146580006, 146585766, 146607726, 146618490, 146633130, 146642922, 146659642, 146665906, 146685866, 146696842, 146711482, 146719594, 146741266, 146748586, 146766730, 146777716, 146789396, 146799956, 146821932, 146828412, 146849652, 146857140, 146870900, 146881484, 146900492, 146907788, 146925372, 146936364, 146948892] 21955 146526764 = some 146948892 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_22019 : CheckedPrefix 22019 147382834 :=
  extend_prefix prefix_through_21987 (show checkRows [146959364, 146979344, 146985200, 147007190, 147018182, 147032842, 147042262, 147059318, 147065942, 147087938, 147098274, 147112938, 147120938, 147139754, 147146666, 147168668, 147179668, 147191332, 147202334, 147223910, 147230150, 147250454, 147258854, 147271174, 147282178, 147304190, 147311522, 147325346, 147336098, 147350338, 147361138, 147382834] 21987 146948892 = some 147382834 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_22051 : CheckedPrefix 22051 147811966 :=
  extend_prefix prefix_through_22019 (show checkRows [147388690, 147409210, 147417130, 147431806, 147442814, 147460414, 147467754, 147489780, 147500792, 147513368, 147522176, 147544206, 147551118, 147571138, 147581654, 147592406, 147601838, 147623874, 147631218, 147653256, 147661320, 147675360, 147686172, 147704388, 147711028, 147728660, 147739460, 147754156, 147764140, 147784876, 147789916, 147811966] 22019 147382834 = some 147811966 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_22083 : CheckedPrefix 22083 148239402 :=
  extend_prefix prefix_through_22051 (show checkRows [147822622, 147837322, 147848348, 147864348, 147871692, 147889644, 147900364, 147913972, 147922788, 147943140, 147950492, 147972554, 147981962, 147993722, 148003002, 148025068, 148032412, 148053692, 148062516, 148075116, 148085676, 148107748, 148114516, 148132156, 148143192, 148156512, 148165368, 148187446, 148193078, 148214778, 148225578, 148239402] 22051 147811966 = some 148239402 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_22115 : CheckedPrefix 22115 148669744 :=
  extend_prefix prefix_through_22083 (show checkRows [148250442, 148265562, 148272906, 148293282, 148303282, 148317538, 148326186, 148348276, 148354564, 148376656, 148387702, 148399462, 148410502, 148431418, 148438474, 148455274, 148462954, 148477306, 148488058, 148508518, 148515862, 148533542, 148543010, 148557746, 148568798, 148590906, 148596186, 148618296, 148629336, 148641000, 148652056, 148669744] 22083 148239402 = some 148669744 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_22147 : CheckedPrefix 22147 149101456 :=
  extend_prefix prefix_through_22115 (show checkRows [148676656, 148697456, 148708514, 148722914, 148730402, 148750502, 148757870, 148779992, 148791052, 148802652, 148812156, 148830300, 148837660, 148859788, 148868636, 148883384, 148893424, 148915556, 148921316, 148938020, 148949084, 148963436, 148974504, 148994784, 149000544, 149019516, 149030586, 149043786, 149054794, 149071930, 149079310, 149101456] 22115 148669744 = some 149101456 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_22179 : CheckedPrefix 22179 149530404 :=
  extend_prefix prefix_through_22147 (show checkRows [149110864, 149124856, 149133696, 149154528, 149161248, 149183400, 149192760, 149202840, 149213480, 149235636, 149243016, 149265174, 149274006, 149288438, 149297930, 149319458, 149326842, 149341242, 149352324, 149367084, 149377452, 149396448, 149402352, 149424522, 149435082, 149449050, 149460136, 149477856, 149483616, 149505396, 149515620, 149530404] 22147 149101456 = some 149530404 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_22211 : CheckedPrefix 22211 149962468 :=
  extend_prefix prefix_through_22179 (show checkRows [149539268, 149560868, 149568260, 149587268, 149597940, 149608692, 149619784, 149639944, 149647168, 149669356, 149676940, 149690572, 149700940, 149723132, 149730476, 149747372, 149758052, 149770652, 149780732, 149802572, 149808332, 149830384, 149840816, 149855612, 149864252, 149882012, 149889412, 149911148, 149922220, 149935660, 149944540, 149962468] 22179 149530404 = some 149962468 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_22243 : CheckedPrefix 22243 150395854 :=
  extend_prefix prefix_through_22211 (show checkRows [149969860, 149991748, 150002444, 150014284, 150025388, 150045884, 150051956, 150072852, 150080852, 150095648, 150106448, 150128288, 150135680, 150150800, 150161912, 150176192, 150187304, 150209532, 150214716, 150234036, 150243540, 150258360, 150269476, 150287260, 150294172, 150315772, 150326890, 150339562, 150348394, 150369646, 150376366, 150395854] 22211 149962468 = some 150395854 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_22275 : CheckedPrefix 22275 150822998 :=
  extend_prefix prefix_through_22243 (show checkRows [150406678, 150418534, 150428026, 150450272, 150457616, 150478676, 150487476, 150502308, 150513432, 150529752, 150537168, 150554968, 150565144, 150579976, 150590716, 150612974, 150617966, 150639918, 150651048, 150665448, 150675128, 150692408, 150699824, 150718904, 150729416, 150743096, 150751416, 150773686, 150780854, 150803126, 150812198, 150822998] 22243 150395854 = some 150822998 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_22307 : CheckedPrefix 22307 151265996 :=
  extend_prefix prefix_through_22275 (show checkRows [150834134, 150856410, 150863586, 150885864, 150894760, 150907480, 150917752, 150940034, 150947450, 150965274, 150975394, 150988066, 150997570, 151019110, 151025046, 151047336, 151058480, 151073336, 151084256, 151098368, 151105792, 151126052, 151137200, 151152064, 151160944, 151182448, 151188712, 151211014, 151221254, 151233142, 151243690, 151265996] 22275 150822998 = some 151265996 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_22339 : CheckedPrefix 22339 151698598 :=
  extend_prefix prefix_through_22307 (show checkRows [151272236, 151291352, 151299800, 151314056, 151325208, 151347048, 151354484, 151372332, 151381884, 151396332, 151407490, 151427770, 151433530, 151452730, 151463890, 151476634, 151487794, 151504354, 151511674, 151533650, 151544810, 151559678, 151566398, 151588430, 151595870, 151617210, 151627506, 151639410, 151650546, 151669686, 151676598, 151698598] 22307 151265996 = some 151698598 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_22371 : CheckedPrefix 22371 152130840 :=
  extend_prefix prefix_through_22339 (show checkRows [151707526, 151721046, 151732216, 151754558, 151760606, 151777886, 151789058, 151802738, 151813538, 151835886, 151841806, 151860166, 151870246, 151885146, 151896322, 151913090, 151920218, 151942214, 151951790, 151966126, 151974190, 151996114, 152003566, 152022646, 152033826, 152043906, 152054826, 152077192, 152084616, 152106984, 152115928, 152130840] 22339 151698598 = some 152130840 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_22403 : CheckedPrefix 22403 152569114 :=
  extend_prefix prefix_through_22371 (show checkRows [152139672, 152160312, 152167032, 152184832, 152196016, 152210932, 152221888, 152240104, 152246056, 152268436, 152278696, 152293600, 152304784, 152320624, 152326384, 152348344, 152359096, 152373112, 152382064, 152404454, 152411894, 152431046, 152442242, 152454178, 152464338, 152486734, 152494198, 152514862, 152522542, 152536582, 152547274, 152569114] 22371 152130840 = some 152569114 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_22435 : CheckedPrefix 22435 153001718 :=
  extend_prefix prefix_through_22403 (show checkRows [152576578, 152594498, 152605026, 152616546, 152627746, 152650154, 152656058, 152678090, 152688410, 152702810, 152712410, 152730338, 152737794, 152759410, 152769590, 152783942, 152792294, 152811506, 152818706, 152839794, 152851002, 152861562, 152872774, 152894614, 152900950, 152921330, 152930298, 152945250, 152956450, 152978882, 152986358, 153001718] 22403 152569114 = some 153001718 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_22467 : CheckedPrefix 22467 153436960 :=
  extend_prefix prefix_through_22435 (show checkRows [153012638, 153027542, 153037886, 153059126, 153064246, 153086686, 153096262, 153111222, 153122022, 153139710, 153146766, 153169212, 153179772, 153192588, 153201548, 153220268, 153227748, 153250200, 153261216, 153273168, 153282768, 153303888, 153310944, 153332760, 153341736, 153356708, 153366908, 153386156, 153393068, 153411036, 153421984, 153436960] 22435 153001718 = some 153436960 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_22499 : CheckedPrefix 22499 153878250 :=
  extend_prefix prefix_through_22467 (show checkRows [153447840, 153470308, 153475396, 153496868, 153507892, 153521452, 153532012, 153548812, 153556300, 153573148, 153584386, 153599002, 153607962, 153630442, 153637930, 153660412, 153669052, 153681036, 153692278, 153714454, 153721942, 153743866, 153752122, 153764218, 153775462, 153797602, 153804730, 153821050, 153831418, 153846414, 153856050, 153878250] 22467 153436960 = some 153878250 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_22531 : CheckedPrefix 22531 154316284 :=
  extend_prefix prefix_through_22499 (show checkRows [153884250, 153906750, 153918000, 153931824, 153942576, 153957984, 153964584, 153986704, 153997264, 154011664, 154020664, 154043174, 154049510, 154071498, 154082754, 154093986, 154104354, 154123714, 154131166, 154150462, 154159454, 154174466, 154185726, 154207926, 154215430, 154232070, 154241718, 154256730, 154266970, 154287754, 154293754, 154316284] 22499 153878250 = some 154316284 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_22563 : CheckedPrefix 22563 154750432 :=
  extend_prefix prefix_through_22531 (show checkRows [154327204, 154339300, 154349956, 154367980, 154375468, 154397248, 154408268, 154421908, 154429300, 154451840, 154458368, 154480910, 154492174, 154504126, 154515398, 154534718, 154542230, 154564778, 154572778, 154587810, 154599082, 154620430, 154626838, 154643446, 154654722, 154669410, 154680688, 154701904, 154707792, 154725312, 154736176, 154750432] 22531 154316284 = some 154750432 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_22595 : CheckedPrefix 22595 155191442 :=
  extend_prefix prefix_through_22563 (show checkRows [154761712, 154779760, 154787280, 154809846, 154818486, 154833530, 154842170, 154864740, 154871220, 154893792, 154905078, 154915158, 154925654, 154947914, 154955194, 154977370, 154986394, 155000218, 155009890, 155030410, 155037930, 155055994, 155066774, 155081830, 155093122, 155112442, 155118442, 155138602, 155149866, 155164010, 155173370, 155191442] 22563 154750432 = some 155191442 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_22627 : CheckedPrefix 22627 155633416 :=
  extend_prefix prefix_through_22595 (show checkRows [155197874, 155220030, 155231328, 155245908, 155254868, 155277140, 155284672, 155304040, 155315340, 155326220, 155337308, 155357180, 155364668, 155386272, 155393184, 155408256, 155419560, 155442172, 155449708, 155467796, 155478036, 155490924, 155501928, 155524546, 155529922, 155552542, 155563852, 155578932, 155588532, 155606532, 155614056, 155633416] 22595 155191442 = some 155633416 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_22659 : CheckedPrefix 22659 156070874 :=
  extend_prefix prefix_through_22627 (show checkRows [155644728, 155658984, 155667624, 155686344, 155693384, 155714264, 155725580, 155737628, 155748944, 155771580, 155777460, 155800098, 155809122, 155824214, 155835534, 155858176, 155865088, 155880592, 155890888, 155905984, 155916640, 155936240, 155942240, 155964890, 155974586, 155989670, 156000710, 156017958, 156025382, 156047738, 156059066, 156070874] 22627 155633416 = some 156070874 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_22691 : CheckedPrefix 22691 156515494 :=
  extend_prefix prefix_through_22659 (show checkRows [156079034, 156099194, 156106742, 156129102, 156140430, 156152510, 156162218, 156183674, 156191226, 156213894, 156222958, 156236638, 156247006, 156265726, 156273282, 156291402, 156302738, 156317854, 156327710, 156350388, 156355572, 156377604, 156387904, 156403024, 156414048, 156430752, 156437880, 156457284, 156468612, 156483732, 156492804, 156515494] 22659 156070874 = some 156515494 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_22723 : CheckedPrefix 22723 156958978 :=
  extend_prefix prefix_through_22691 (show checkRows [156522694, 156543314, 156553034, 156564298, 156575642, 156598338, 156605250, 156627948, 156636988, 156649132, 156660482, 156682802, 156689522, 156706658, 156718010, 156732626, 156742346, 156765054, 156771102, 156792054, 156802678, 156817462, 156828502, 156842422, 156849982, 156872698, 156883714, 156898858, 156907818, 156930538, 156937018, 156958978] 22691 156515494 = some 156958978 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_22755 : CheckedPrefix 22755 157396816 :=
  extend_prefix prefix_through_22723 (show checkRows [156968482, 156980482, 156990802, 157013528, 157021096, 157039336, 157048424, 157063576, 157074940, 157097368, 157104928, 157123112, 157132520, 157145000, 157156368, 157179106, 157185154, 157207894, 157219046, 157231358, 157242726, 157260918, 157268022, 157289274, 157299394, 157314558, 157321758, 157344508, 157351996, 157374316, 157385296, 157396816] 22723 156958978 = some 157396816 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_22787 : CheckedPrefix 22787 157844266 :=
  extend_prefix prefix_through_22755 (show checkRows [157408192, 157427692, 157435276, 157455956, 157465044, 157480164, 157490928, 157510512, 157516992, 157534464, 157545846, 157561022, 157572398, 157595166, 157600446, 157619958, 157631342, 157646522, 157657658, 157675858, 157682770, 157705546, 157715302, 157730482, 157738930, 157758370, 157765962, 157788744, 157800008, 157810088, 157821480, 157844266] 22755 157396816 = some 157844266 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_22819 : CheckedPrefix 22819 158288714 :=
  extend_prefix prefix_through_22787 (show checkRows [157851826, 157872850, 157881586, 157896426, 157905066, 157926846, 157934126, 157951790, 157962830, 157977038, 157988436, 158007972, 158013732, 158036382, 158046894, 158060694, 158072094, 158090334, 158096814, 158119620, 158131020, 158146224, 158155344, 158178154, 158185754, 158205302, 158214902, 158226134, 158236694, 158259510, 158267114, 158288714] 22787 157844266 = some 158288714 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_22851 : CheckedPrefix 22851 158726498 :=
  extend_prefix prefix_through_22819 (show checkRows [158296490, 158311702, 158323112, 158345120, 158352704, 158369104, 158380304, 158393336, 158403848, 158426024, 158432104, 158453320, 158464728, 158479344, 158489088, 158507352, 158514232, 158536472, 158547272, 158561792, 158570912, 158588912, 158596364, 158618724, 158630144, 158642320, 158653742, 158673542, 158679686, 158702150, 158711270, 158726498] 22819 158288714 = some 158726498 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_22883 : CheckedPrefix 22883 159175754 :=
  extend_prefix prefix_through_22851 (show checkRows [158737474, 158760326, 158767334, 158782982, 158794406, 158808806, 158819186, 158842044, 158848092, 158870952, 158880192, 158895432, 158906856, 158924008, 158931352, 158952448, 158963880, 158975760, 158984904, 159007774, 159015390, 159037918, 159049354, 159061354, 159070426, 159093302, 159100502, 159123078, 159130758, 159145430, 159156182, 159175754] 22851 158726498 = some 159175754 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_22915 : CheckedPrefix 22915 159619466 :=
  extend_prefix prefix_through_22883 (show checkRows [159183378, 159200802, 159212244, 159227496, 159238936, 159261292, 159266476, 159287276, 159298412, 159312476, 159323922, 159341202, 159348690, 159368310, 159379652, 159393988, 159403108, 159426008, 159432928, 159455176, 159464968, 159477160, 159487720, 159510626, 159517842, 159539982, 159548718, 159561798, 159573190, 159594010, 159601138, 159619466] 22883 159175754 = some 159619466 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_22947 : CheckedPrefix 22947 160061168 :=
  extend_prefix prefix_through_22915 (show checkRows [159630218, 159645494, 159655310, 159675470, 159681550, 159704470, 159715702, 159730930, 159741330, 159756930, 159764570, 159787170, 159798626, 159813910, 159823078, 159844990, 159851038, 159871198, 159882664, 159893704, 159904744, 159927680, 159935324, 159954140, 159962780, 159978068, 159989538, 160012480, 160020096, 160036992, 160045872, 160061168] 22915 159619466 = some 160061168 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_22979 : CheckedPrefix 22979 160514564 :=
  extend_prefix prefix_through_22947 (show checkRows [160072640, 160095104, 160100864, 160123368, 160134168, 160147272, 160158228, 160176588, 160184236, 160205096, 160215680, 160230980, 160238660, 160261620, 160269012, 160291974, 160303454, 160315694, 160327176, 160345608, 160352328, 160374972, 160384156, 160397116, 160408600, 160431572, 160438124, 160456484, 160467940, 160482196, 160493684, 160514564] 22947 160061168 = some 160514564 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_23011 : CheckedPrefix 23011 160959860 :=
  extend_prefix prefix_through_22979 (show checkRows [160520676, 160540080, 160551570, 160566474, 160576458, 160594842, 160602498, 160625178, 160635018, 160649994, 160657914, 160680546, 160688194, 160711186, 160722682, 160733050, 160744546, 160764706, 160772370, 160795050, 160803850, 160816650, 160826010, 160849012, 160856572, 160874380, 160885882, 160901218, 160912706, 160931282, 160936850, 160959860] 22979 160514564 = some 160959860 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_23043 : CheckedPrefix 23043 161409858 :=
  extend_prefix prefix_through_23011 (show checkRows [160970300, 160985636, 160996796, 161015204, 161021732, 161044748, 161055564, 161070908, 161080108, 161103128, 161110796, 161126636, 161138140, 161150380, 161161468, 161184494, 161191694, 161214722, 161222450, 161237786, 161249298, 161271558, 161278518, 161295798, 161306406, 161319558, 161331076, 161354114, 161360258, 161383298, 161394498, 161409858] 23011 160959860 = some 161409858 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_23075 : CheckedPrefix 23075 161855850 :=
  extend_prefix prefix_through_23043 (show checkRows [161419722, 161436442, 161443746, 161465562, 161476650, 161490762, 161499962, 161518970, 161526138, 161549190, 161560716, 161572364, 161582764, 161605820, 161612300, 161635358, 161644574, 161659946, 161670578, 161693640, 161701080, 161716872, 161727780, 161741700, 161752932, 161773348, 161779492, 161802562, 161812354, 161827734, 161839050, 161855850] 23043 161409858 = some 161855850 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_23107 : CheckedPrefix 23107 162306064 :=
  extend_prefix prefix_through_23075 (show checkRows [161863530, 161886070, 161896550, 161909654, 161918870, 161941950, 161949642, 161972122, 161983210, 161994874, 162004090, 162027176, 162034088, 162055068, 162064300, 162079252, 162090252, 162110040, 162117732, 162135492, 162147036, 162162432, 162173980, 162197078, 162201878, 162223190, 162234740, 162249140, 162260084, 162278564, 162286264, 162306064] 23075 161855850 = some 162306064 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_23139 : CheckedPrefix 23139 162753870 :=
  extend_prefix prefix_through_23107 (show checkRows [162317296, 162332700, 162341940, 162362840, 162370472, 162392760, 162401832, 162413448, 162425004, 162448120, 162455824, 162478504, 162487208, 162500384, 162510884, 162532772, 162540132, 162558132, 162569292, 162583500, 162593244, 162616044, 162622188, 162645318, 162656882, 162670882, 162682138, 162697978, 162705658, 162727418, 162738462, 162753870] 23107 162306064 = some 162753870 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_23171 : CheckedPrefix 23171 163205458 :=
  extend_prefix prefix_through_23139 (show checkRows [162762318, 162785070, 162791118, 162814260, 162824740, 162837076, 162848416, 162871192, 162878896, 162898732, 162907972, 162923404, 162934972, 162956188, 162963420, 162980220, 162990132, 163004892, 163016470, 163039628, 163045772, 163066364, 163077596, 163090820, 163102400, 163120320, 163126800, 163149966, 163161486, 163176930, 163184850, 163205458] 23139 162753870 = some 163205458 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_23203 : CheckedPrefix 23203 163660346 :=
  extend_prefix prefix_through_23171 (show checkRows [163213178, 163236350, 163247936, 163260176, 163271760, 163289400, 163297124, 163318508, 163327148, 163342600, 163353952, 163376800, 163383136, 163401680, 163413272, 163428352, 163437952, 163461140, 163467316, 163487188, 163497844, 163513288, 163524884, 163543436, 163551164, 163574360, 163584296, 163597256, 163606216, 163629416, 163637144, 163660346] 23171 163205458 = some 163660346 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_23235 : CheckedPrefix 23235 164105120 :=
  extend_prefix prefix_through_23203 (show checkRows [163671946, 163681162, 163692442, 163714618, 163722346, 163745554, 163753954, 163769422, 163779358, 163802266, 163809754, 163828322, 163839922, 163855042, 163864978, 163884058, 163890106, 163911206, 163922118, 163937598, 163949206, 163967766, 163974318, 163997544, 164009156, 164023940, 164032740, 164054172, 164061212, 164081120, 164092736, 164105120] 23203 163660346 = some 164105120 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_23267 : CheckedPrefix 23267 164563206 :=
  extend_prefix prefix_through_23235 (show checkRows [164116352, 164138348, 164146088, 164167944, 164175816, 164190936, 164202556, 164223676, 164230780, 164249372, 164260740, 164273700, 164285316, 164308152, 164314152, 164337402, 164349026, 164363810, 164372810, 164391410, 164398322, 164419778, 164430978, 164446482, 164455778, 164475710, 164483462, 164506142, 164517758, 164528798, 164540430, 164563206] 23235 164105120 = some 164563206 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_23299 : CheckedPrefix 23299 165017134 :=
  extend_prefix prefix_through_23267 (show checkRows [164569830, 164593098, 164601642, 164617154, 164628786, 164650098, 164657838, 164672958, 164683078, 164698594, 164710018, 164733296, 164739440, 164761940, 164771912, 164786168, 164797808, 164816432, 164824192, 164844352, 164855552, 164868848, 164877552, 164900842, 164908594, 164931886, 164942902, 164955318, 164964534, 164987830, 164994870, 165017134] 23267 164563206 = some 165017134 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_23331 : CheckedPrefix 23331 165464926 :=
  extend_prefix prefix_through_23299 (show checkRows [165026414, 165041930, 165053330, 165073298, 165081058, 165099154, 165110494, 165125086, 165136738, 165156178, 165161362, 165184672, 165195712, 165210400, 165222056, 165240704, 165248096, 165268076, 165279516, 165295056, 165303376, 165326696, 165333560, 165356520, 165365928, 165378328, 165389776, 165413102, 165420878, 165443598, 165452926, 165464926] 23299 165017134 = some 165464926 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_23363 : CheckedPrefix 23363 165924364 :=
  extend_prefix prefix_through_23331 (show checkRows [165475942, 165499274, 165507050, 165524234, 165535898, 165551450, 165561446, 165584784, 165590992, 165612944, 165623544, 165638544, 165650208, 165664992, 165672768, 165695448, 165706200, 165721320, 165730640, 165752744, 165759368, 165780488, 165792164, 165804548, 165816224, 165839580, 165846876, 165866196, 165875412, 165889764, 165901444, 165924364] 23331 165464926 = some 165924364 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_23395 : CheckedPrefix 23395 166375942 :=
  extend_prefix prefix_through_23363 (show checkRows [165931324, 165950012, 165960020, 165975596, 165986684, 166010052, 166015812, 166039182, 166050866, 166063970, 166074050, 166090050, 166097826, 166120866, 166132554, 166148138, 166156106, 166179158, 166186934, 166209902, 166221134, 166233598, 166244218, 166262650, 166270442, 166292582, 166301934, 166316718, 166327470, 166350558, 166357230, 166375942] 23363 165924364 = some 166375942 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_23427 : CheckedPrefix 23427 166829150 :=
  extend_prefix prefix_through_23395 (show checkRows [166387638, 166401798, 166413496, 166436894, 166442654, 166462706, 166474406, 166489414, 166501114, 166519114, 166526658, 166549714, 166558354, 166573042, 166582402, 166605202, 166613002, 166634602, 166645778, 166656434, 166668138, 166691554, 166699354, 166720634, 166729994, 166745114, 166755110, 166778078, 166785758, 166804478, 166814462, 166829150] 23395 166375942 = some 166829150 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_23459 : CheckedPrefix 23459 167290810 :=
  extend_prefix prefix_through_23427 (show checkRows [166840862, 166860938, 166866538, 166889968, 166901168, 166916432, 166928148, 166946292, 166952772, 166975168, 166986886, 167001286, 167010630, 167031930, 167039742, 167058558, 167070278, 167082758, 167093846, 167117292, 167125100, 167148240, 167156160, 167171792, 167181392, 167204300, 167212112, 167230872, 167242584, 167255976, 167267352, 167290810] 23427 166829150 = some 167290810 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_23491 : CheckedPrefix 23491 167746258 :=
  extend_prefix prefix_through_23459 (show checkRows [167296442, 167319066, 167330796, 167344836, 167354868, 167371284, 167379104, 167401784, 167413516, 167429160, 167438544, 167458620, 167466396, 167489868, 167500428, 167512908, 167524644, 167546724, 167552772, 167575756, 167585132, 167600780, 167612264, 167634704, 167642048, 167656448, 167668190, 167683846, 167695558, 167718682, 167724730, 167746258] 23459 167290810 = some 167746258 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_23523 : CheckedPrefix 23523 168200970 :=
  extend_prefix prefix_through_23491 (show checkRows [167756314, 167771514, 167782554, 167800698, 167807738, 167831234, 167842574, 167855966, 167865166, 167888266, 167896098, 167918346, 167929098, 167941626, 167951130, 167972490, 167980314, 168003822, 168013222, 168027942, 168039694, 168059842, 168067678, 168086486, 168098242, 168112498, 168123178, 168145858, 168151234, 168174166, 168185290, 168200970] 23491 167746258 = some 168200970 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_23555 : CheckedPrefix 23555 168657938 :=
  extend_prefix prefix_through_23523 (show checkRows [168212730, 168231530, 168239366, 168259526, 168270534, 168283734, 168292374, 168315904, 168323392, 168346592, 168356432, 168368960, 168380720, 168404256, 168412100, 168435638, 168444118, 168456646, 168468190, 168489910, 168497686, 168515350, 168526870, 168542142, 168551886, 168575434, 168581674, 168603074, 168614338, 168630034, 168641810, 168657938] 23523 168200970 = some 168657938 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_23587 : CheckedPrefix 23587 169118206 :=
  extend_prefix prefix_through_23555 (show checkRows [168665138, 168688694, 168700472, 168716176, 168724816, 168748376, 168754136, 168777698, 168789122, 168801682, 168813464, 168837030, 168844870, 168863014, 168872438, 168887990, 168899470, 168920890, 168928746, 168946346, 168956426, 168971546, 168983334, 169004070, 169010310, 169033890, 169044762, 169058226, 169068786, 169087090, 169094950, 169118206] 23555 168657938 = some 169118206 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_23619 : CheckedPrefix 23619 169575244 :=
  extend_prefix prefix_through_23587 (show checkRows [169129998, 169145718, 169153782, 169176582, 169184438, 169208030, 169219530, 169230090, 169241162, 169261382, 169268510, 169292108, 169301388, 169317120, 169328920, 169352522, 169359242, 169378122, 169388202, 169403322, 169414170, 169437778, 169444066, 169464298, 169476102, 169490886, 169502692, 169521580, 169529260, 169549420, 169559500, 169575244] 23587 169118206 = some 169575244 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_23651 : CheckedPrefix 23651 170038492 :=
  extend_prefix prefix_through_23619 (show checkRows [169584684, 169605276, 169612836, 169636458, 169648266, 169659066, 169670878, 169694504, 169701624, 169725252, 169734084, 169749836, 169759916, 169783548, 169790748, 169808892, 169820052, 169835808, 169847352, 169865712, 169871984, 169895076, 169906896, 169922016, 169933280, 169952192, 169958936, 169979288, 169991096, 170006860, 170015260, 170038492] 23619 169575244 = some 170038492 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_23683 : CheckedPrefix 23683 170499054 :=
  extend_prefix prefix_through_23651 (show checkRows [170046268, 170065708, 170077534, 170089342, 170101166, 170124206, 170132090, 170155290, 170162778, 170177058, 170188888, 170212550, 170219718, 170238646, 170250478, 170263414, 170274934, 170298602, 170304890, 170328560, 170339280, 170353824, 170363328, 170382248, 170390136, 170413812, 170425650, 170441418, 170450634, 170469642, 170477534, 170499054] 23651 170038492 = some 170499054 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_23715 : CheckedPrefix 23715 170956032 :=
  extend_prefix prefix_through_23683 (show checkRows [170510454, 170523078, 170533998, 170557684, 170564308, 170587996, 170596972, 170612364, 170624208, 170645376, 170652536, 170668760, 170680600, 170696392, 170707272, 170729136, 170735376, 170758768, 170768920, 170784720, 170796568, 170813768, 170821652, 170845052, 170856904, 170870440, 170879920, 170903320, 170910232, 170932892, 170944512, 170956032] 23683 170499054 = some 170956032 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_23747 : CheckedPrefix 23747 171423922 :=
  extend_prefix prefix_through_23715 (show checkRows [170965272, 170988312, 170995968, 171019686, 171029158, 171044970, 171056394, 171076722, 171084618, 171101898, 171113760, 171128120, 171139976, 171163256, 171168632, 171191096, 171202232, 171218000, 171229866, 171248266, 171255658, 171275998, 171285838, 171301198, 171310686, 171334426, 171342334, 171366076, 171376060, 171388716, 171400176, 171423922] 23715 170956032 = some 171423922 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_23779 : CheckedPrefix 23779 171884438 :=
  extend_prefix prefix_through_23747 (show checkRows [171431834, 171451994, 171460994, 171473090, 171484962, 171508714, 171516346, 171535346, 171547222, 171563058, 171573234, 171595938, 171601698, 171625458, 171637230, 171652894, 171663838, 171679966, 171687390, 171711156, 171723036, 171737940, 171747444, 171769044, 171775812, 171799584, 171811470, 171824110, 171835982, 171856862, 171864782, 171884438] 23747 171423922 = some 171884438 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_23811 : CheckedPrefix 23811 172343332 :=
  extend_prefix prefix_through_23779 (show checkRows [171893398, 171909250, 171919370, 171941738, 171949658, 171968138, 171978326, 171994166, 172005398, 172029186, 172034946, 172058058, 172069946, 172082186, 172094082, 172113114, 172121034, 172144330, 172155994, 172171858, 172179538, 172203338, 172211270, 172233230, 172244030, 172256174, 172268076, 172287300, 172294980, 172317940, 172327460, 172343332] 23779 171884438 = some 172343332 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_23843 : CheckedPrefix 23843 172812866 :=
  extend_prefix prefix_through_23811 (show checkRows [172355236, 172379048, 172385852, 172403132, 172414076, 172428988, 172440896, 172464714, 172471050, 172490730, 172502322, 172518198, 172530102, 172549142, 172555982, 172579808, 172589312, 172603664, 172613192, 172637022, 172644942, 172668774, 172679974, 172690822, 172702422, 172723982, 172731598, 172754638, 172764110, 172779986, 172789346, 172812866] 23811 172343332 = some 172812866 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_23875 : CheckedPrefix 23875 173274222 :=
  extend_prefix prefix_through_23843 (show checkRows [172820810, 172838810, 172850732, 172866628, 172877428, 172897864, 172904104, 172925224, 172936840, 172952740, 172964666, 172982234, 172988954, 173012810, 173024510, 173038910, 173048446, 173071978, 173079658, 173100070, 173111302, 173123398, 173135330, 173158346, 173165258, 173189126, 173196326, 173211878, 173223782, 173247654, 173255222, 173274222] 23843 172812866 = some 173274222 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_23907 : CheckedPrefix 23907 173732890 :=
  extend_prefix prefix_through_23875 (show checkRows [173285814, 173299422, 173311360, 173335238, 173341574, 173361494, 173373434, 173388482, 173398706, 173416626, 173424582, 173448468, 173460404, 173476328, 173485880, 173506352, 173513552, 173537444, 173548460, 173560988, 173572412, 173595248, 173602064, 173625962, 173635482, 173650842, 173661210, 173682010, 173689882, 173706250, 173718202, 173732890] 23875 173274222 = some 173732890 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_23939 : CheckedPrefix 23939 174206510 :=
  extend_prefix prefix_through_23907 (show checkRows [173744482, 173768390, 173774758, 173798668, 173808748, 173824684, 173835544, 173854672, 173862640, 173886556, 173898514, 173911186, 173919634, 173942278, 173950234, 173973602, 173985562, 173996762, 174007010, 174030530, 174038498, 174062426, 174071994, 174087942, 174099462, 174118326, 174126302, 174145446, 174155686, 174171286, 174183254, 174206510] 23907 173732890 = some 174206510 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_23971 : CheckedPrefix 23971 174671222 :=
  extend_prefix prefix_through_23939 (show checkRows [174211694, 174235278, 174247248, 174262472, 174273992, 174293144, 174300488, 174319088, 174331060, 174347008, 174356568, 174379920, 174387888, 174410416, 174420160, 174432928, 174444576, 174468532, 174475792, 174496528, 174506096, 174519704, 174531684, 174554844, 174562828, 174581996, 174593436, 174609408, 174619584, 174641364, 174647252, 174671222] 23939 174206510 = some 174671222 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_24003 : CheckedPrefix 24003 175134648 :=
  extend_prefix prefix_through_23971 (show checkRows [174682262, 174697862, 174709848, 174726168, 174733944, 174757920, 174769260, 174785244, 174793884, 174817864, 174824704, 174847832, 174859816, 174871336, 174883084, 174905388, 174913380, 174932916, 174942508, 174957028, 174969020, 174993012, 175000572, 175019764, 175030036, 175045156, 175056076, 175079740, 175086140, 175110140, 175121040, 175134648] 23971 174671222 = some 175134648 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_24035 : CheckedPrefix 24035 175602558 :=
  extend_prefix prefix_through_24003 (show checkRows [175145912, 175165112, 175173112, 175197118, 175209118, 175224718, 175232950, 175255102, 175262494, 175283374, 175295380, 175308180, 175319412, 175339284, 175347288, 175371306, 175380906, 175395882, 175407892, 175431914, 175437674, 175456274, 175467954, 175483970, 175495982, 175520010, 175526346, 175546938, 175558938, 175574958, 175586718, 175602558] 24003 175134648 = some 175602558 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_24067 : CheckedPrefix 24067 176073000 :=
  extend_prefix prefix_through_24035 (show checkRows [175610566, 175632238, 175641838, 175657858, 175667458, 175690642, 175698654, 175722696, 175734716, 175745660, 175756580, 175780316, 175788284, 175812332, 175820972, 175837004, 175847300, 175870928, 175878488, 175896536, 175908056, 175922636, 175934120, 175954700, 175961100, 175985160, 175996912, 176011696, 176023472, 176042720, 176049560, 176073000] 24035 175602558 = some 176073000 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_24099 : CheckedPrefix 24099 176539896 :=
  extend_prefix prefix_through_24067 (show checkRows [176083920, 176099600, 176108784, 176132854, 176140278, 176159718, 176171754, 176184474, 176195562, 176219638, 176227662, 176249442, 176257506, 176272818, 176284858, 176308940, 176316932, 176336196, 176348238, 176361198, 176373238, 176393974, 176399734, 176423824, 176435200, 176451256, 176461576, 176480296, 176488296, 176512392, 176524440, 176539896] 24067 176073000 = some 176539896 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_24131 : CheckedPrefix 24131 177009720 :=
  extend_prefix prefix_through_24099 (show checkRows [176549496, 176568216, 176575560, 176599662, 176611102, 176623950, 176635278, 176659384, 176666104, 176690212, 176699852, 176714756, 176725636, 176749748, 176757784, 176772760, 176784816, 176800892, 176812532, 176836292, 176842628, 176866748, 176877080, 176890520, 176902184, 176921384, 176929424, 176952480, 176963232, 176976984, 176986056, 177009720] 24099 176539896 = some 177009720 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_24163 : CheckedPrefix 24163 177482384 :=
  extend_prefix prefix_through_24131 (show checkRows [177017760, 177041892, 177052852, 177065716, 177076036, 177100172, 177108164, 177131964, 177140924, 177155756, 177167826, 177188514, 177196546, 177214066, 177226138, 177242230, 177254302, 177275902, 177281182, 177305332, 177317404, 177333148, 177344284, 177363604, 177370804, 177389620, 177401396, 177417500, 177427100, 177450572, 177458624, 177482384] 24131 177009720 = some 177482384 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_24195 : CheckedPrefix 24195 177946294 :=
  extend_prefix prefix_through_24163 (show checkRows [177492728, 177505544, 177517304, 177537584, 177545072, 177569240, 177578904, 177592704, 177604788, 177627888, 177635376, 177654696, 177666776, 177682892, 177692252, 177716430, 177722190, 177746370, 177758242, 177774358, 177786446, 177803006, 177810734, 177833306, 177845398, 177860038, 177869318, 177892070, 177898982, 177921302, 177933398, 177946294] 24163 177482384 = some 177946294 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_24227 : CheckedPrefix 24227 178420912 :=
  extend_prefix prefix_through_24195 (show checkRows [177957822, 177982018, 177989794, 178010530, 178019330, 178035458, 178047558, 178071760, 178079824, 178098592, 178107664, 178123800, 178135064, 178158668, 178165100, 178186100, 178198204, 178212028, 178224134, 178242726, 178250790, 178274550, 178286658, 178300914, 178309170, 178332882, 178340202, 178364424, 178376520, 178388040, 178400152, 178420912] 24195 177946294 = some 178420912 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_24259 : CheckedPrefix 24259 178895656 :=
  extend_prefix prefix_through_24227 (show checkRows [178428976, 178453204, 178462892, 178478572, 178489708, 178511728, 178518640, 178537360, 178549168, 178565320, 178577438, 178601676, 178608076, 178628848, 178639408, 178655568, 178665648, 178683504, 178691568, 178715814, 178726182, 178741958, 178751558, 178775808, 178783536, 178807404, 178819284, 178829364, 178841460, 178865400, 178872840, 178895656] 24227 178420912 = some 178895656 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_24291 : CheckedPrefix 24291 179363034 :=
  extend_prefix prefix_through_24259 (show checkRows [178905352, 178921524, 178931916, 178954884, 178962948, 178981428, 178992448, 179008624, 179020756, 179041552, 179048016, 179070408, 179081928, 179097048, 179108904, 179128304, 179134832, 179156892, 179168772, 179184956, 179194652, 179218932, 179226492, 179247300, 179258484, 179271428, 179283570, 179307546, 179314586, 179338542, 179346846, 179363034] 24259 178895656 = some 179363034 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_24323 : CheckedPrefix 24323 179839926 :=
  extend_prefix prefix_through_24291 (show checkRows [179375178, 179398026, 179406122, 179424938, 179437082, 179449754, 179461902, 179483522, 179490002, 179513006, 179524710, 179540910, 179550990, 179570430, 179578530, 179602506, 179614338, 179629890, 179637570, 179657370, 179665466, 179689146, 179701302, 179714262, 179726418, 179750734, 179757646, 179781590, 179790806, 179805326, 179817486, 179839926] 24291 179363034 = some 179839926 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_24355 : CheckedPrefix 24355 180308922 :=
  extend_prefix prefix_through_24323 (show checkRows [179848030, 179864590, 179876752, 179891728, 179903888, 179928216, 179934696, 179958160, 179967520, 179983740, 179995378, 180014098, 180021586, 180045922, 180057766, 180070726, 180080454, 180104454, 180112566, 180134686, 180146078, 180159038, 180168974, 180192974, 180201086, 180223550, 180233270, 180249502, 180261662, 180282242, 180289442, 180308922] 24323 179839926 = some 180308922 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_24387 : CheckedPrefix 24387 180782676 :=
  extend_prefix prefix_through_24355 (show checkRows [180321098, 180336586, 180348106, 180372464, 180377840, 180400752, 180411984, 180428220, 180440400, 180458080, 180465880, 180486412, 180498588, 180514832, 180524576, 180548946, 180557058, 180581430, 180591870, 180603870, 180614910, 180637986, 180645602, 180669980, 180679132, 180692740, 180704692, 180728380, 180736444, 180755948, 180767916, 180782676] 24355 180308922 = some 180782676 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_24419 : CheckedPrefix 24419 181262160 :=
  extend_prefix prefix_through_24387 (show checkRows [180792180, 180815728, 180822208, 180846598, 180858790, 180874614, 180886810, 180902170, 180909802, 180933382, 180944462, 180960722, 180970322, 180992834, 180999722, 181023042, 181035242, 181048250, 181060452, 181084858, 181092922, 181111882, 181121642, 181137554, 181149010, 181173422, 181180910, 181199342, 181209710, 181225982, 181237742, 181262160] 24387 180782676 = some 181262160 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_24451 : CheckedPrefix 24451 181736618 :=
  extend_prefix prefix_through_24419 (show checkRows [181267920, 181292340, 181304550, 181318494, 181330254, 181349774, 181357430, 181379966, 181391726, 181407022, 181415374, 181437574, 181445702, 181469622, 181481178, 181494138, 181505978, 181526918, 181535062, 181559500, 181568332, 181584624, 181595624, 181620066, 181626978, 181646530, 181658018, 181673698, 181685858, 181709222, 181715702, 181736618] 24419 181262160 = some 181736618 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_24483 : CheckedPrefix 24483 182210094 :=
  extend_prefix prefix_through_24451 (show checkRows [181748842, 181761802, 181774028, 181793036, 181801180, 181824940, 181835416, 181851136, 181860912, 181884912, 181893012, 181916020, 181927060, 181938196, 181949476, 181973332, 181981484, 182005952, 182015736, 182032044, 182041548, 182066020, 182074176, 182091776, 182103536, 182119376, 182131614, 182150910, 182157054, 182181534, 182193774, 182210094] 24451 181736618 = some 182210094 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_24515 : CheckedPrefix 24515 182687818 :=
  extend_prefix prefix_through_24483 (show checkRows [182222334, 182241358, 182247598, 182271518, 182283758, 182300066, 182309426, 182332610, 182340098, 182361086, 182372966, 182385286, 182397526, 182418326, 182426486, 182450984, 182459384, 182475716, 182487966, 182512134, 182520294, 182537766, 182550018, 182563986, 182575106, 182599614, 182605662, 182629854, 182642078, 182658418, 182668210, 182687818] 24483 182210094 = some 182687818 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_24547 : CheckedPrefix 24547 183166884 :=
  extend_prefix prefix_through_24515 (show checkRows [182695954, 182720470, 182731030, 182745870, 182755662, 182775822, 182783742, 182807950, 182820210, 182833170, 182845432, 182869958, 182876870, 182900090, 182908970, 182922794, 182935058, 182959590, 182967318, 182984118, 182996382, 183012738, 183025006, 183049030, 183055558, 183076678, 183087190, 183103390, 183114526, 183134158, 183142338, 183166884] 24515 182687818 = some 183166884 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_24579 : CheckedPrefix 24579 183641704 :=
  extend_prefix prefix_through_24547 (show checkRows [183177828, 183191772, 183201572, 183226122, 183233322, 183257262, 183269538, 183282626, 183293138, 183315794, 183323978, 183347898, 183357690, 183374058, 183386338, 183404818, 183412562, 183431058, 183443098, 183458578, 183470386, 183494566, 183499750, 183524320, 183536604, 183552984, 183564144, 183583784, 183591976, 183613036, 183625324, 183641704] 24547 183166884 = some 183641704 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_24611 : CheckedPrefix 24611 184121366 :=
  extend_prefix prefix_through_24579 (show checkRows [183651528, 183675540, 183683220, 183704820, 183715332, 183727172, 183738800, 183762296, 183770480, 183794636, 183804468, 183818508, 183830156, 183854748, 183862944, 183882616, 183892696, 183909076, 183919576, 183942712, 183949112, 183973304, 183985604, 184001612, 184013912, 184029464, 184037660, 184060020, 184072308, 184087428, 184096756, 184121366] 24579 183641704 = some 184121366 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_24643 : CheckedPrefix 24643 184602174 :=
  extend_prefix prefix_through_24611 (show checkRows [184128374, 184152674, 184164554, 184177658, 184189178, 184213454, 184220894, 184241990, 184251830, 184267622, 184278974, 184303596, 184311372, 184330972, 184341520, 184357936, 184369896, 184392276, 184398836, 184423466, 184435778, 184448450, 184460546, 184478690, 184486898, 184511118, 184523214, 184539174, 184546854, 184570854, 184578846, 184602174] 24611 184121366 = some 184602174 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_24675 : CheckedPrefix 24675 185074904 :=
  extend_prefix prefix_through_24643 (show checkRows [184614174, 184626654, 184638976, 184660060, 184667548, 184692040, 184701000, 184715760, 184728084, 184752372, 184759404, 184779124, 184790740, 184807176, 184819504, 184844162, 184850690, 184870130, 184880570, 184897010, 184909338, 184929066, 184937286, 184960486, 184971046, 184987486, 184997350, 185022020, 185030212, 185052632, 185063864, 185074904] 24643 184602174 = some 185074904 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_24707 : CheckedPrefix 24707 185561588 :=
  extend_prefix prefix_through_24675 (show checkRows [185086784, 185111460, 185119668, 185141844, 185151700, 185167252, 185177332, 185202014, 185209054, 185228798, 185241140, 185256260, 185268596, 185289752, 185296328, 185321018, 185333362, 185349822, 185362168, 185380088, 185387144, 185411840, 185423904, 185440368, 185449008, 185472240, 185480072, 185501240, 185513528, 185526488, 185537708, 185561588] 24675 185074904 = some 185561588 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_24739 : CheckedPrefix 24739 186041000 :=
  extend_prefix prefix_through_24707 (show checkRows [185569428, 185594136, 185602584, 185619056, 185631408, 185654208, 185662440, 185682208, 185694160, 185706880, 185718496, 185741896, 185748424, 185772668, 185784720, 185800560, 185811144, 185829624, 185837208, 185861544, 185872744, 185889228, 185899116, 185920308, 185928516, 185953248, 185965384, 185977672, 185990024, 186013880, 186020360, 186041000] 24707 185561588 = some 186041000 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_24771 : CheckedPrefix 24771 186519862 :=
  extend_prefix prefix_through_24739 (show checkRows [186050888, 186067376, 186079520, 186103928, 186112168, 186128968, 186141340, 186157468, 186169260, 186194008, 186200008, 186224240, 186233456, 186249440, 186261816, 186281616, 186289864, 186313300, 186325678, 186339718, 186349606, 186372106, 186380358, 186405120, 186417120, 186429216, 186439296, 186464062, 186472126, 186494206, 186504110, 186519862] 24739 186041000 = some 186519862 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_24803 : CheckedPrefix 24803 187008410 :=
  extend_prefix prefix_through_24771 (show checkRows [186531102, 186552330, 186560586, 186580386, 186592050, 186608562, 186619986, 186644346, 186649914, 186674694, 186687084, 186702084, 186714468, 186734292, 186742068, 186763308, 186775700, 186792224, 186801728, 186824600, 186832856, 186857648, 186866888, 186878984, 186891380, 186915860, 186924124, 186948922, 186958522, 186972682, 186985082, 187008410] 24771 186519862 = some 187008410 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_24835 : CheckedPrefix 24835 187487134 :=
  extend_prefix prefix_through_24803 (show checkRows [187015898, 187033498, 187045666, 187062202, 187072810, 187097618, 187104226, 187128418, 187140822, 187157346, 187169082, 187186074, 187193434, 187215082, 187227490, 187244034, 187253250, 187278070, 187285126, 187309606, 187321478, 187334678, 187347090, 187368690, 187376962, 187398238, 187407358, 187423198, 187435486, 187458994, 187467270, 187487134] 24803 187008410 = some 187487134 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_24867 : CheckedPrefix 24867 187969596 :=
  extend_prefix prefix_through_24835 (show checkRows [187497766, 187513318, 187524598, 187548958, 187555294, 187580134, 187592554, 187605658, 187618078, 187637950, 187645950, 187670796, 187683212, 187698212, 187706612, 187731462, 187739238, 187763206, 187774630, 187787878, 187799302, 187819894, 187828174, 187853032, 187861992, 187878564, 187890564, 187913840, 187920752, 187940640, 187953072, 187969596] 24835 187487134 = some 187969596 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_24899 : CheckedPrefix 24899 188455464 :=
  extend_prefix prefix_through_24867 (show checkRows [187982028, 188004972, 188011596, 188028876, 188041308, 188057888, 188070324, 188090124, 188098404, 188123280, 188133936, 188150520, 188160440, 188185004, 188191724, 188216292, 188228732, 188239964, 188251844, 188276084, 188283764, 188308652, 188318012, 188334604, 188345188, 188366788, 188375068, 188393404, 188405820, 188421948, 188434128, 188455464] 24867 187969596 = some 188455464 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_24931 : CheckedPrefix 24931 188942812 :=
  extend_prefix prefix_through_24899 (show checkRows [188462024, 188486216, 188498666, 188515262, 188526542, 188545230, 188552334, 188577240, 188588712, 188603760, 188613328, 188637352, 188645608, 188666956, 188679412, 188691412, 188703868, 188728784, 188737088, 188762006, 188770454, 188785574, 188797286, 188822208, 188830128, 188850048, 188861268, 188875500, 188887020, 188911596, 188918220, 188942812] 24899 188455464 = some 188942812 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_24963 : CheckedPrefix 24963 189423184 :=
  extend_prefix prefix_through_24931 (show checkRows [188954692, 188971312, 188981104, 189001048, 189009352, 189032012, 189044108, 189059660, 189069068, 189090404, 189098716, 189123658, 189136122, 189149418, 189161890, 189183490, 189189970, 189214450, 189224410, 189241042, 189253514, 189278466, 189286782, 189302622, 189314334, 189330342, 189342820, 189365500, 189371644, 189396268, 189406960, 189423184] 24931 188942812 = some 189423184 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_24995 : CheckedPrefix 24995 189912942 :=
  extend_prefix prefix_through_24963 (show checkRows [189435508, 189455476, 189463252, 189488218, 189500698, 189514138, 189523178, 189548148, 189556468, 189577972, 189590458, 189603418, 189614074, 189639050, 189646970, 189671948, 189681932, 189697052, 189709542, 189730206, 189738510, 189757374, 189768534, 189785190, 189797682, 189822670, 189828046, 189852598, 189863798, 189880454, 189892950, 189912942] 24963 189423184 = some 189912942 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_25027 : CheckedPrefix 25027 190395954 :=
  extend_prefix prefix_through_24995 (show checkRows [189921270, 189942690, 189954730, 189970090, 189980090, 190003982, 190012298, 190035018, 190044954, 190058282, 190070784, 190094304, 190102624, 190127264, 190136864, 190151120, 190162352, 190187364, 190194924, 190214932, 190226996, 190243076, 190253792, 190278488, 190285112, 190309812, 190322322, 190338090, 190349354, 190363754, 190371818, 190395954] 24995 189912942 = some 190395954 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_25059 : CheckedPrefix 25059 190883834 :=
  extend_prefix prefix_through_25027 (show checkRows [190408466, 190424990, 190434998, 190460028, 190467132, 190492164, 190504680, 190518024, 190529384, 190554420, 190562052, 190583220, 190593204, 190608884, 190620728, 190645376, 190653720, 190673752, 190684480, 190699000, 190711000, 190735336, 190741976, 190764056, 190776580, 190790884, 190803410, 190823450, 190831514, 190856570, 190867130, 190883834] 25027 190395954 = some 190883834 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_25091 : CheckedPrefix 25091 191372706 :=
  extend_prefix prefix_through_25059 (show checkRows [190892378, 190916102, 190924454, 190949094, 190960614, 190973958, 190986258, 191007738, 191016090, 191037930, 191047434, 191063754, 191076282, 191101354, 191108482, 191127042, 191139578, 191154986, 191167524, 191191764, 191197524, 191219016, 191231556, 191248260, 191260800, 191280064, 191288128, 191313214, 191323966, 191340690, 191349906, 191372706] 25059 190883834 = some 191372706 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_25123 : CheckedPrefix 25123 191862966 :=
  extend_prefix prefix_through_25091 (show checkRows [191380386, 191404366, 191416912, 191428336, 191440880, 191465976, 191474072, 191497832, 191507832, 191524560, 191534280, 191557440, 191565792, 191585872, 191598424, 191615160, 191627712, 191647872, 191654352, 191679462, 191691558, 191706758, 191718854, 191738942, 191745278, 191770394, 191782274, 191799014, 191808998, 191834118, 191842230, 191862966] 25091 191372706 = some 191862966 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_25155 : CheckedPrefix 25155 192346702 :=
  extend_prefix prefix_through_25123 (show checkRows [191874366, 191887566, 191899374, 191924500, 191932852, 191956036, 191964628, 191981380, 191993620, 192018100, 192026220, 192044460, 192057020, 192070628, 192083196, 192107220, 192113908, 192138208, 192149800, 192165032, 192175784, 192195288, 192202848, 192227994, 192240566, 192256966, 192267006, 192288558, 192296878, 192322030, 192334606, 192346702] 25123 191862966 = some 192346702 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_25187 : CheckedPrefix 25187 192842130 :=
  extend_prefix prefix_through_25155 (show checkRows [192358582, 192381442, 192388618, 192413458, 192422674, 192439446, 192451458, 192476620, 192484972, 192502204, 192514786, 192531562, 192542122, 192567290, 192573994, 192599164, 192609244, 192626020, 192638260, 192656980, 192665364, 192689044, 192701632, 192714592, 192724656, 192747744, 192756132, 192781314, 192793890, 192806562, 192817314, 192842130] 25155 192346702 = some 192842130 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_25219 : CheckedPrefix 25219 193333804 :=
  extend_prefix prefix_through_25187 (show checkRows [192850522, 192875710, 192884830, 192901570, 192913714, 192934594, 192941506, 192961658, 192974254, 192990526, 193002790, 193027654, 193033414, 193055254, 193067854, 193084054, 193096654, 193116534, 193124934, 193144806, 193156774, 193173574, 193183654, 193207366, 193214966, 193238834, 193249634, 193262754, 193275298, 193300198, 193308586, 193333804] 25187 192842130 = some 193333804 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_25251 : CheckedPrefix 25251 193818724 :=
  extend_prefix prefix_through_25219 (show checkRows [193343020, 193357420, 193370030, 193392950, 193401350, 193421510, 193434122, 193450934, 193460918, 193486146, 193492642, 193516754, 193528562, 193544066, 193554866, 193572002, 193580402, 193605638, 193618256, 193634632, 193644712, 193669324, 193676524, 193701766, 193714386, 193725906, 193737546, 193762792, 193771176, 193792812, 193802812, 193818724] 25219 193333804 = some 193818724 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_25283 : CheckedPrefix 25283 194316568 :=
  extend_prefix prefix_through_25251 (show checkRows [193831020, 193856272, 193864192, 193884392, 193893992, 193910828, 193923212, 193945388, 193952108, 193977368, 193989240, 194003640, 194016264, 194035704, 194044124, 194067084, 194079716, 194096560, 194104768, 194129320, 194137096, 194162044, 194174680, 194188120, 194200440, 194221032, 194228672, 194252448, 194262432, 194278968, 194291608, 194316568] 25251 193818724 = some 194316568 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_25315 : CheckedPrefix 25315 194804946 :=
  extend_prefix prefix_through_25283 (show checkRows [194323624, 194342248, 194354576, 194371432, 194383528, 194405308, 194412028, 194433700, 194446344, 194463204, 194475850, 194496082, 194503762, 194528402, 194538338, 194555186, 194563986, 194589286, 194597718, 194623020, 194635668, 194647188, 194659840, 194685146, 194692922, 194718230, 194728350, 194742270, 194753022, 194776830, 194785266, 194804946] 25283 194316568 = some 194804946 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_25347 : CheckedPrefix 25347 195291862 :=
  extend_prefix prefix_through_25315 (show checkRows [194817602, 194833730, 194846388, 194868084, 194874804, 194900124, 194911624, 194927728, 194939392, 194959632, 194966760, 194989440, 195002096, 195018980, 195028452, 195053364, 195061804, 195081124, 195093500, 195106988, 195119652, 195143028, 195151188, 195176526, 195185166, 195202058, 195214728, 195240070, 195247750, 195267334, 195278422, 195291862] 25315 194804946 = some 195291862 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_25379 : CheckedPrefix 25379 195793332 :=
  extend_prefix prefix_through_25347 (show checkRows [195304534, 195329882, 195336122, 195361122, 195373794, 195390642, 195401502, 195419902, 195428350, 195453706, 195465946, 195482482, 195492594, 195514326, 195522774, 195546174, 195558078, 195570750, 195582270, 195607636, 195614836, 195639080, 195648824, 195665732, 195678416, 195703788, 195712244, 195729044, 195740564, 195755924, 195768612, 195793332] 25347 195291862 = some 195793332 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_25411 : CheckedPrefix 25411 196289102 :=
  extend_prefix prefix_through_25379 (show checkRows [195799956, 195823828, 195834412, 195851332, 195863284, 195883588, 195892048, 195916904, 195928424, 195941384, 195951536, 195976926, 195985022, 196009970, 196022666, 196036202, 196047074, 196072130, 196080002, 196103082, 196113162, 196130094, 196141806, 196162326, 196170390, 196190710, 196203412, 196220332, 196233004, 196258412, 196263692, 196289102] 25379 195793332 = some 196289102 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_25443 : CheckedPrefix 25443 196777990 :=
  extend_prefix prefix_through_25411 (show checkRows [196301806, 196318270, 196330750, 196347646, 196356094, 196377874, 196390334, 196406750, 196416350, 196439450, 196447442, 196472864, 196483712, 196497152, 196509864, 196534704, 196542480, 196567420, 196577588, 196592036, 196602916, 196627444, 196635868, 196656212, 196668928, 196685488, 196695784, 196721222, 196727878, 196749910, 196762630, 196777990] 25411 196289102 = some 196777990 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_25475 : CheckedPrefix 25475 197276396 :=
  extend_prefix prefix_through_25443 (show checkRows [196790710, 196808134, 196816614, 196842060, 196854780, 196870716, 196880876, 196905476, 196912676, 196938128, 196948688, 196962256, 196974352, 196999808, 197008292, 197030108, 197039612, 197055452, 197067716, 197093178, 197101658, 197120138, 197130314, 197145962, 197158694, 197184162, 197190930, 197216400, 197229072, 197243616, 197256036, 197276396] 25443 196777990 = some 197276396 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_25507 : CheckedPrefix 25507 197772576 :=
  extend_prefix prefix_through_25475 (show checkRows [197284076, 197309132, 197321870, 197337854, 197345918, 197371010, 197379170, 197403138, 197415282, 197428866, 197441608, 197461408, 197469760, 197494820, 197505012, 197521364, 197534108, 197556572, 197563844, 197584236, 197596980, 197613972, 197624772, 197649636, 197656036, 197677888, 197690288, 197707288, 197720024, 197740424, 197748200, 197772576] 25475 197276396 = some 197772576 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_25539 : CheckedPrefix 25539 198266616 :=
  extend_prefix prefix_through_25507 (show checkRows [197783496, 197798936, 197809136, 197834288, 197842784, 197867444, 197880200, 197891864, 197904620, 197927084, 197935588, 197958988, 197967948, 197984508, 197995440, 198020962, 198029458, 198049858, 198062620, 198079252, 198092012, 198113852, 198120188, 198143288, 198155048, 198172064, 198184064, 198204488, 198211400, 198236936, 198249592, 198266616] 25507 197772576 = some 198266616 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_25571 : CheckedPrefix 25571 198762776 :=
  extend_prefix prefix_through_25539 (show checkRows [198276824, 198302364, 198309924, 198331044, 198343284, 198355764, 198368244, 198393300, 198401812, 198426452, 198435092, 198451028, 198463796, 198485796, 198494312, 198513608, 198526384, 198540976, 198552760, 198577840, 198584560, 198610120, 198622900, 198639940, 198649780, 198670228, 198678748, 198703588, 198715364, 198732392, 198742616, 198762776] 25539 198266616 = some 198762776 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_25603 : CheckedPrefix 25603 199265406 :=
  extend_prefix prefix_through_25571 (show checkRows [198771296, 198796524, 198808620, 198820620, 198832764, 198858340, 198865396, 198890974, 198901198, 198918250, 198931040, 198956622, 198964302, 198980430, 198992050, 199009102, 199021894, 199047482, 199054298, 199079570, 199090514, 199106642, 199119182, 199139654, 199148078, 199169438, 199182236, 199195964, 199206204, 199231804, 199239804, 199265406] 25571 198762776 = some 199265406 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_25635 : CheckedPrefix 25635 199757114 :=
  extend_prefix prefix_through_25603 (show checkRows [199277790, 199291422, 199301862, 199326558, 199334238, 199359846, 199369254, 199386326, 199398422, 199420370, 199428902, 199448774, 199461574, 199478650, 199491458, 199513218, 199518978, 199544598, 199556830, 199572382, 199585190, 199605190, 199613730, 199635654, 199648086, 199665170, 199674450, 199698390, 199706838, 199732470, 199743450, 199757114] 25603 199265406 = some 199757114 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_25667 : CheckedPrefix 25667 200263670 :=
  extend_prefix prefix_through_25635 (show checkRows [199767866, 199792646, 199801190, 199826828, 199837068, 199850028, 199862848, 199888490, 199897034, 199916570, 199929392, 199946120, 199957064, 199980728, 199987208, 200012520, 200023960, 200040024, 200052624, 200070192, 200078736, 200104392, 200117220, 200134320, 200144576, 200169788, 200176412, 200199732, 200212532, 200225524, 200238004, 200263670] 25635 199757114 = some 200263670 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_25699 : CheckedPrefix 25699 200762288 :=
  extend_prefix prefix_through_25667 (show checkRows [200271590, 200292326, 200301926, 200318558, 200331390, 200357062, 200364822, 200383542, 200394462, 200411526, 200423982, 200449660, 200456444, 200481644, 200494484, 200509148, 200521988, 200540628, 200549184, 200573344, 200584576, 200601700, 200610484, 200635036, 200643596, 200669288, 200681664, 200695344, 200706864, 200728884, 200737448, 200762288] 25667 200263670 = some 200762288 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_25731 : CheckedPrefix 25731 201256514 :=
  extend_prefix prefix_through_25699 (show checkRows [200772528, 200788320, 200800920, 200826622, 200833534, 200853502, 200866354, 200880754, 200893606, 200918722, 200925570, 200947602, 200960450, 200977586, 200988674, 201008546, 201017114, 201042830, 201052790, 201069934, 201080206, 201104142, 201112710, 201137518, 201150046, 201161806, 201173974, 201197710, 201206158, 201229538, 201239378, 201256514] 25699 200762288 = some 201256514 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_25763 : CheckedPrefix 25763 201763784 :=
  extend_prefix prefix_through_25731 (show checkRows [201267530, 201293262, 201301838, 201322422, 201335286, 201351654, 201363750, 201385806, 201391566, 201417306, 201429906, 201447066, 201459930, 201479370, 201486714, 201512460, 201524940, 201542100, 201552300, 201575700, 201583764, 201604068, 201616704, 201629504, 201642016, 201667132, 201675556, 201701314, 201709762, 201726322, 201738022, 201763784] 25731 201256514 = some 201763784 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_25795 : CheckedPrefix 25795 202258066 :=
  extend_prefix prefix_through_25763 (show checkRows [201771848, 201792456, 201804336, 201819024, 201831904, 201857248, 201864112, 201889882, 201901978, 201917378, 201928382, 201948982, 201957526, 201982982, 201995870, 202011710, 202022014, 202043182, 202051774, 202074742, 202086422, 202100102, 202112994, 202138434, 202145778, 202168818, 202179130, 202196322, 202207842, 202233634, 202242226, 202258066] 25763 201763784 = some 202258066 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_25827 : CheckedPrefix 25827 202760932 :=
  extend_prefix prefix_through_25795 (show checkRows [202270962, 202288158, 202301056, 202326854, 202333574, 202359374, 202369742, 202386302, 202399202, 202418210, 202425250, 202450730, 202463626, 202478362, 202488218, 202513490, 202522058, 202547478, 202560384, 202574144, 202585184, 202608644, 202616564, 202642382, 202652702, 202668902, 202681812, 202701972, 202710548, 202731188, 202743716, 202760932] 25795 202258066 = some 202760932 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_25859 : CheckedPrefix 25859 203268798 :=
  extend_prefix prefix_through_25827 (show checkRows [202772652, 202797336, 202803096, 202826928, 202839840, 202856688, 202869604, 202890268, 202898876, 202921016, 202933934, 202949054, 202958270, 202984110, 202992462, 203017662, 203027742, 203041518, 203054440, 203080286, 203088878, 203114726, 203123926, 203138686, 203151006, 203176506, 203184786, 203205466, 203218266, 203233242, 203244318, 203268798] 25827 202760932 = some 203268798 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_25891 : CheckedPrefix 25891 203773152 :=
  extend_prefix prefix_through_25859 (show checkRows [203275678, 203299178, 203311850, 203328554, 203341034, 203358746, 203367350, 203393216, 203405648, 203422892, 203432396, 203457596, 203464316, 203490188, 203502348, 203515548, 203528484, 203554020, 203562156, 203584332, 203594668, 203611920, 203624860, 203646460, 203655076, 203674996, 203685832, 203703088, 203716016, 203741904, 203748800, 203773152] 25859 203268798 = some 203773152 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_25923 : CheckedPrefix 25923 204272082 :=
  extend_prefix prefix_through_25891 (show checkRows [203786096, 203800784, 203812444, 203833156, 203841028, 203864212, 203876576, 203893472, 203902112, 203927516, 203936144, 203962046, 203974990, 203987470, 204000422, 204022622, 204030686, 204054590, 204064950, 204082218, 204094698, 204120610, 204128002, 204148162, 204158962, 204175810, 204188768, 204214686, 204221598, 204242850, 204254802, 204272082] 25891 203773152 = some 204272082 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_25955 : CheckedPrefix 25955 204779356 :=
  extend_prefix prefix_through_25923 (show checkRows [204285042, 204304242, 204312530, 204336090, 204347178, 204363810, 204374178, 204400108, 204408748, 204434680, 204447646, 204458014, 204470974, 204496174, 204503974, 204529912, 204540280, 204557572, 204567940, 204593882, 204601978, 204622730, 204635702, 204652442, 204664394, 204684554, 204691434, 204717384, 204730344, 204747144, 204759420, 204779356] 25923 204272082 = some 204779356 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_25987 : CheckedPrefix 25987 205286092 :=
  extend_prefix prefix_through_25955 (show checkRows [204786700, 204812300, 204825278, 204841534, 204850814, 204874766, 204883418, 204905666, 204918646, 204932470, 204945452, 204970268, 204978908, 205004876, 205013612, 205029332, 205041932, 205066520, 205074296, 205095056, 205107216, 205122048, 205134588, 205160172, 205167084, 205193064, 205204864, 205222180, 205232932, 205253716, 205262116, 205286092] 25955 204779356 = some 205286092 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_26019 : CheckedPrefix 26019 205786428 :=
  extend_prefix prefix_through_25987 (show checkRows [205298764, 205316088, 205325944, 205347472, 205355680, 205377760, 205390400, 205404256, 205416928, 205442924, 205450340, 205476338, 205485938, 205503110, 205516110, 205542112, 205549952, 205567760, 205580762, 205598098, 205611098, 205636238, 205642766, 205666742, 205677878, 205692662, 205705668, 205724148, 205732788, 205758804, 205771812, 205786428] 25987 205286092 = some 205786428 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_26051 : CheckedPrefix 26051 206297936 :=
  extend_prefix prefix_through_26019 (show checkRows [205796828, 205822848, 205831520, 205857000, 205870008, 205883848, 205893208, 205917688, 205926328, 205952356, 205962148, 205979500, 205992508, 206014816, 206023492, 206043652, 206056060, 206071780, 206084476, 206108500, 206114260, 206140300, 206152844, 206170204, 206182428, 206203260, 206211936, 206233896, 206245416, 206261832, 206272232, 206297936] 26019 205786428 = some 206297936 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_26083 : CheckedPrefix 26083 206805254 :=
  extend_prefix prefix_through_26051 (show checkRows [206305904, 206331956, 206343116, 206356940, 206369964, 206395584, 206403984, 206426424, 206436840, 206450664, 206463456, 206489064, 206497704, 206516904, 206529936, 206547312, 206557896, 206583636, 206589876, 206614236, 206627268, 206644644, 206657680, 206675440, 206683760, 206709456, 206720592, 206737976, 206748344, 206772044, 206779172, 206805254] 26051 206297936 = some 206805254 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_26115 : CheckedPrefix 26115 207309910 :=
  extend_prefix prefix_through_26083 (show checkRows [206818294, 206831542, 206844584, 206869280, 206877968, 206900324, 206910756, 206926740, 206938580, 206964308, 206973004, 206992588, 207003724, 207021120, 207034168, 207060266, 207066986, 207092438, 207105038, 207118478, 207130478, 207150366, 207158574, 207184680, 207197400, 207214788, 207223716, 207249826, 207258018, 207284130, 207295990, 207309910] 26083 206805254 = some 207309910 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_26147 : CheckedPrefix 26147 207819282 :=
  extend_prefix prefix_through_26115 (show checkRows [207322966, 207343126, 207351826, 207377944, 207388376, 207405788, 207418460, 207444260, 207451700, 207469700, 207482762, 207500174, 207512494, 207535790, 207542126, 207564518, 207577214, 207594014, 207606830, 207627734, 207635654, 207661290, 207672486, 207689910, 207700358, 207726498, 207735210, 207759330, 207771426, 207783234, 207795522, 207819282] 26115 207309910 = some 207819282 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_26179 : CheckedPrefix 26179 208333496 :=
  extend_prefix prefix_through_26147 (show checkRows [207827994, 207853734, 207864174, 207880806, 207891990, 207918142, 207926854, 207947774, 207959822, 207977258, 207988458, 208010058, 208016970, 208043130, 208055982, 208071534, 208084134, 208105062, 208112454, 208138294, 208151374, 208165774, 208176238, 208202408, 208211120, 208233548, 208246044, 208259964, 208273020, 208299196, 208307920, 208333496] 26147 207819282 = some 208333496 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_26211 : CheckedPrefix 26211 208837576 :=
  extend_prefix prefix_through_26179 (show checkRows [208341176, 208358624, 208369856, 208396038, 208404758, 208425702, 208438794, 208452906, 208465998, 208492186, 208499098, 208522898, 208535986, 208553446, 208564666, 208583386, 208591738, 208614970, 208628068, 208644868, 208655268, 208676436, 208684356, 208710558, 208723658, 208737626, 208750728, 208776504, 208783416, 208809624, 208820104, 208837576] 26179 208333496 = some 208837576 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_26243 : CheckedPrefix 26243 209350662 :=
  extend_prefix prefix_through_26211 (show checkRows [208850680, 208874500, 208882692, 208900500, 208913044, 208930504, 208943612, 208969508, 208975844, 209000036, 209011268, 209028748, 209040588, 209061548, 209069828, 209096054, 209108846, 209123822, 209133902, 209158574, 209167310, 209192798, 209204894, 209217374, 209228606, 209254842, 209263586, 209288426, 209298666, 209316158, 209329278, 209350662] 26211 208837576 = some 209350662 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_26275 : CheckedPrefix 26275 209859374 :=
  extend_prefix prefix_through_26243 (show checkRows [209359410, 209379570, 209391490, 209407618, 209419906, 209446154, 209452154, 209478404, 209491528, 209509024, 209522150, 209542566, 209551302, 209571102, 209583522, 209601026, 209610626, 209636886, 209645634, 209671896, 209682984, 209696040, 209708580, 209734846, 209742766, 209768686, 209778766, 209793670, 209806790, 209829974, 209838374, 209859374] 26243 209350662 = some 209859374 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_26307 : CheckedPrefix 26307 210366878 :=
  extend_prefix prefix_through_26275 (show checkRows [209872510, 209889070, 209900326, 209924206, 209931118, 209956718, 209969070, 209986590, 209999730, 210017730, 210025794, 210051714, 210064194, 210080826, 210090346, 210116146, 210123634, 210149926, 210163072, 210177088, 210189472, 210215768, 210224516, 210244100, 210254580, 210270500, 210283650, 210309018, 210317722, 210338762, 210350030, 210366878] 26275 209859374 = some 210366878 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_26339 : CheckedPrefix 26339 210886968 :=
  extend_prefix prefix_through_26307 (show checkRows [210380030, 210406338, 210413346, 210439258, 210449818, 210464770, 210477646, 210497518, 210505582, 210531898, 210545056, 210561976, 210570808, 210597128, 210605608, 210629528, 210642688, 210655648, 210668810, 210691370, 210700138, 210726122, 210736650, 210753810, 210766466, 210791234, 210797714, 210817778, 210830930, 210848486, 210860630, 210886968] 26307 210366878 = some 210886968 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_26371 : CheckedPrefix 26371 211397432 :=
  extend_prefix prefix_through_26339 (show checkRows [210893976, 210915816, 210928986, 210946542, 210959214, 210978334, 210987114, 211013460, 211024740, 211042304, 211051904, 211076216, 211084856, 211109480, 211122656, 211134656, 211146616, 211172972, 211181332, 211207036, 211217564, 211234364, 211245620, 211271300, 211279412, 211300500, 211313682, 211328402, 211341458, 211364054, 211371062, 211397432] 26339 210886968 = some 211397432 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_26403 : CheckedPrefix 26403 211908474 :=
  extend_prefix prefix_through_26371 (show checkRows [211409888, 211427056, 211440242, 211461242, 211468730, 211493066, 211504946, 211522514, 211533058, 211556818, 211565610, 211588218, 211600506, 211614570, 211627518, 211653904, 211662688, 211686668, 211694732, 211711364, 211724556, 211750948, 211759476, 211780588, 211793784, 211808832, 211821768, 211848166, 211854566, 211879398, 211892250, 211908474] 26371 211397432 = some 211908474 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_26435 : CheckedPrefix 26435 212421552 :=
  extend_prefix prefix_through_26403 (show checkRows [211919034, 211940154, 211948902, 211975308, 211988508, 212006112, 212016048, 212036628, 212045028, 212070948, 212083828, 212097892, 212109988, 212136404, 212143316, 212168796, 212179356, 212196968, 212208968, 212235390, 212244174, 212262174, 212275134, 212291942, 212305154, 212328050, 212335090, 212361520, 212372656, 212388496, 212401712, 212421552] 26403 211908474 = some 212421552 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_26467 : CheckedPrefix 26467 212937788 :=
  extend_prefix prefix_through_26435 (show checkRows [212430360, 212456796, 212470014, 212485110, 212495670, 212521782, 212529846, 212555406, 212567406, 212580846, 212592174, 212618070, 212626134, 212652582, 212662702, 212680330, 212692746, 212715414, 212724230, 212741510, 212754734, 212772370, 212785598, 212812056, 212818104, 212843956, 212856956, 212874596, 212887812, 212908404, 212916404, 212937788] 26435 212421552 = some 212937788 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_26499 : CheckedPrefix 26499 213450842 :=
  extend_prefix prefix_through_26467 (show checkRows [212949980, 212966492, 212977076, 213003188, 213012004, 213037304, 213048104, 213062184, 213075420, 213098380, 213107200, 213133678, 213144238, 213158062, 213171302, 213197342, 213206166, 213227350, 213238870, 213256366, 213266446, 213292934, 213299990, 213325974, 213338790, 213356450, 213368666, 213386810, 213395258, 213421754, 213435002, 213450842] 26467 212937788 = some 213450842 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_26531 : CheckedPrefix 26531 213971804 :=
  extend_prefix prefix_through_26499 (show checkRows [213461242, 213487742, 213495302, 213520230, 213533478, 213546438, 213559206, 213583662, 213592310, 213614990, 213624590, 213642262, 213655510, 213682022, 213690842, 213712050, 213723402, 213741078, 213754336, 213779680, 213785824, 213809924, 213822948, 213838068, 213850596, 213871796, 213880636, 213906476, 213919724, 213936860, 213945932, 213971804] 26499 213450842 = some 213971804 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_26563 : CheckedPrefix 26563 214488644 :=
  extend_prefix prefix_through_26531 (show checkRows [213979724, 214004060, 214017326, 214030766, 214043486, 214064798, 214073642, 214100180, 214110788, 214128464, 214141136, 214163816, 214171304, 214192536, 214204776, 214222472, 214235744, 214261964, 214268924, 214291676, 214304948, 214322212, 214333412, 214354020, 214362868, 214389424, 214400764, 214417036, 214427532, 214454092, 214462444, 214488644] 26531 213971804 = some 214488644 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_26595 : CheckedPrefix 26595 214997974 :=
  extend_prefix prefix_through_26563 (show checkRows [214501412, 214511972, 214524860, 214550540, 214559180, 214585586, 214596210, 214612850, 214623218, 214649790, 214658358, 214679598, 214691598, 214709310, 214722366, 214745142, 214752214, 214777378, 214790668, 214808388, 214821676, 214841260, 214848820, 214872980, 214884948, 214902672, 214913304, 214939894, 214948726, 214970566, 214983862, 214997974] 26563 214488644 = some 214997974 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_26627 : CheckedPrefix 26627 215521440 :=
  extend_prefix prefix_through_26595 (show checkRows [215010934, 215037530, 215044730, 215070866, 215079506, 215097238, 215110210, 215136058, 215144914, 215164882, 215177882, 215193002, 215206298, 215229498, 215236586, 215259818, 215273122, 215290858, 215302258, 215323546, 215332410, 215358366, 215371674, 215388450, 215398130, 215420942, 215429006, 215455214, 215467502, 215481502, 215494814, 215521440] 26595 214997974 = some 215521440 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_26659 : CheckedPrefix 26659 216040248 :=
  extend_prefix prefix_through_26627 (show checkRows [215529024, 215554764, 215565412, 215581492, 215594804, 215621436, 215629884, 215648124, 215661440, 215677808, 215690408, 215715464, 215722376, 215749016, 215759336, 215776720, 215790040, 215811064, 215819944, 215846590, 215859910, 215874814, 215884414, 215910118, 215918998, 215943218, 215956544, 215970752, 215981504, 216005264, 216014144, 216040248] 26627 215521440 = some 216040248 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_26691 : CheckedPrefix 26691 216552560 :=
  extend_prefix prefix_through_26659 (show checkRows [216050328, 216068100, 216081430, 216102454, 216110454, 216131782, 216144850, 216162622, 216175614, 216202282, 216208330, 216234674, 216248002, 216264706, 216278042, 216297242, 216305018, 216327050, 216340388, 216358172, 216368028, 216394708, 216403600, 216430282, 216441706, 216455914, 216468034, 216494720, 216503552, 216528176, 216538160, 216552560] 26659 216040248 = some 216552560 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_26723 : CheckedPrefix 26723 217080610 :=
  extend_prefix prefix_through_26691 (show checkRows [216565904, 216592596, 216601488, 216621648, 216634528, 216650688, 216662124, 216688822, 216695862, 216722562, 216734730, 216751362, 216764706, 216782850, 216791750, 216816870, 216828990, 216846126, 216856806, 216883516, 216891004, 216917716, 216930028, 216943084, 216956440, 216983156, 216991796, 217012556, 217023180, 217040988, 217053888, 217080610] 26691 216552560 = some 217080610 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_26755 : CheckedPrefix 26755 217596066 :=
  extend_prefix prefix_through_26723 (show checkRows [217088930, 217110290, 217121114, 217138514, 217150802, 217177530, 217184010, 217210740, 217223700, 217237956, 217251322, 217272706, 217281602, 217308338, 217321218, 217339038, 217348158, 217369278, 217378190, 217404318, 217417686, 217431942, 217444962, 217467882, 217476786, 217502350, 217512950, 217530230, 217541750, 217567610, 217574666, 217596066] 26723 217080610 = some 217596066 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_26787 : CheckedPrefix 26787 218116278 :=
  extend_prefix prefix_through_26755 (show checkRows [217609442, 217627262, 217639838, 217666596, 217673700, 217696632, 217710012, 217726212, 217739592, 217760392, 217769308, 217792828, 217804252, 217822096, 217832800, 217858144, 217866592, 217892672, 217904832, 217916352, 217929736, 217956512, 217965436, 217991716, 218001508, 218018980, 218030452, 218057234, 218065874, 218085314, 218098422, 218116278] 26755 217596066 = some 218116278 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_26819 : CheckedPrefix 26819 218639132 :=
  extend_prefix prefix_through_26787 (show checkRows [218129238, 218151414, 218158038, 218184390, 218196934, 218213350, 218226746, 218247162, 218253882, 218280342, 218293740, 218311604, 218322164, 218348964, 218357892, 218380824, 218394224, 218408512, 218420872, 218445232, 218454160, 218477776, 218486944, 218504764, 218518168, 218544980, 218553620, 218574260, 218587636, 218602948, 218614388, 218639132] 26787 218116278 = some 218639132 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_26851 : CheckedPrefix 26851 219162672 :=
  extend_prefix prefix_through_26819 (show checkRows [218646236, 218673056, 218686466, 218704346, 218715818, 218735978, 218744362, 218770858, 218783530, 218799730, 218810458, 218833450, 218841514, 218868346, 218881762, 218896066, 218909482, 218935702, 218943262, 218970100, 218979700, 218996772, 219010192, 219035440, 219044384, 219061088, 219074048, 219090896, 219104304, 219131152, 219138272, 219162672] 26819 218639132 = some 219162672 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_26883 : CheckedPrefix 26883 219684748 :=
  extend_prefix prefix_through_26851 (show checkRows [219174096, 219191996, 219204932, 219225732, 219234660, 219261160, 219273544, 219288880, 219298864, 219325724, 219333644, 219360506, 219373178, 219387434, 219398234, 219424634, 219433586, 219460082, 219470826, 219487050, 219500482, 219521362, 219530314, 219551314, 219564750, 219581070, 219594270, 219621148, 219627292, 219654172, 219667612, 219684748] 26851 219162672 = some 219684748 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_26915 : CheckedPrefix 26915 220206774 :=
  extend_prefix prefix_through_26883 (show checkRows [219695788, 219716092, 219725052, 219746964, 219760404, 219778328, 219789080, 219815970, 219824826, 219851718, 219862470, 219875430, 219888550, 219913366, 219922330, 219948466, 219959186, 219974306, 219987756, 220014658, 220023010, 220044530, 220056750, 220074686, 220085846, 220112306, 220118642, 220143954, 220156946, 220174886, 220188342, 220206774] 26883 219684748 = some 220206774 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_26947 : CheckedPrefix 26947 220731692 :=
  extend_prefix prefix_through_26915 (show checkRows [220215742, 220240202, 220253306, 220271234, 220281986, 220308906, 220316586, 220339914, 220353018, 220367338, 220380800, 220407726, 220415406, 220438482, 220449250, 220466730, 220480194, 220505934, 220514778, 220536322, 220546690, 220563970, 220577438, 220600838, 220608006, 220633990, 220646734, 220662118, 220675558, 220695782, 220704746, 220731692] 26915 220206774 = some 220731692 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_26979 : CheckedPrefix 26979 221252070 :=
  extend_prefix prefix_through_26947 (show checkRows [220745164, 220761724, 220770124, 220797074, 220806050, 220833002, 220846478, 220860830, 220873678, 220896778, 220905762, 220932720, 220943472, 220958592, 220970112, 220996560, 221004192, 221025760, 221039008, 221056608, 221070088, 221096728, 221103448, 221126560, 221138800, 221156296, 221169782, 221189462, 221198422, 221224838, 221235878, 221252070] 26947 220731692 = some 221252070 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_27011 : CheckedPrefix 27011 221783584 :=
  extend_prefix prefix_through_26979 (show checkRows [221262150, 221289130, 221298118, 221322538, 221336026, 221348314, 221361574, 221388560, 221396816, 221423472, 221434264, 221452252, 221463772, 221490764, 221498924, 221520516, 221533188, 221551184, 221564682, 221585850, 221593050, 221616810, 221629702, 221647702, 221660806, 221680406, 221688110, 221714766, 221728206, 221746206, 221756574, 221783584] 26979 221252070 = some 221783584 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_27043 : CheckedPrefix 27043 222309484 :=
  extend_prefix prefix_through_27011 (show checkRows [221792584, 221814280, 221826736, 221841136, 221853376, 221880392, 221888816, 221915136, 221924352, 221942364, 221955588, 221982108, 221991100, 222011340, 222024852, 222037812, 222050804, 222077504, 222084160, 222111190, 222124150, 222142170, 222153750, 222175374, 222184374, 222209970, 222222250, 222240274, 222250258, 222273430, 222282442, 222309484] 27011 221783584 = some 222309484 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_27075 : CheckedPrefix 27075 222829822 :=
  extend_prefix prefix_through_27043 (show checkRows [222323004, 222337404, 222350926, 222375118, 222382510, 222407090, 222417890, 222435530, 222449054, 222474014, 222482978, 222501506, 222514178, 222531538, 222544822, 222571880, 222578280, 222605340, 222616932, 222634212, 222646884, 222668532, 222676836, 222703902, 222717102, 222732558, 222743382, 222766702, 222775534, 222802606, 222816142, 222829822] 27043 222309484 = some 222829822 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_27107 : CheckedPrefix 27107 223362572 :=
  extend_prefix prefix_through_27075 (show checkRows [222841414, 222868490, 222877514, 222902498, 222913314, 222930018, 222942318, 222964782, 222973422, 222995086, 223008134, 223026190, 223039726, 223066450, 223072498, 223099588, 223112068, 223128468, 223140348, 223162020, 223171044, 223193976, 223206712, 223224772, 223235572, 223261972, 223271004, 223298106, 223308666, 223321914, 223335466, 223362572] 27075 222829822 = some 223362572 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_27139 : CheckedPrefix 27139 223889780 :=
  extend_prefix prefix_through_27107 (show checkRows [223371572, 223398680, 223409520, 223425000, 223438552, 223464220, 223473256, 223491176, 223504732, 223521892, 223532548, 223559044, 223566212, 223592564, 223605864, 223623944, 223637504, 223655504, 223663664, 223690790, 223704350, 223722434, 223733282, 223758314, 223765226, 223791686, 223805252, 223819508, 223832820, 223857480, 223866524, 223889780] 27107 223362572 = some 223889780 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_27171 : CheckedPrefix 27171 224412798 :=
  extend_prefix prefix_through_27139 (show checkRows [223899988, 223917700, 223930900, 223958042, 223966106, 223987226, 223998818, 224016914, 224029234, 224054770, 224061970, 224087674, 224101242, 224116722, 224130298, 224152018, 224160658, 224185714, 224198890, 224215330, 224224546, 224251378, 224260414, 224286374, 224299954, 224314434, 224326946, 224350226, 224359250, 224386050, 224394690, 224412798] 27139 223889780 = some 224412798 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_27203 : CheckedPrefix 27203 224948104 :=
  extend_prefix prefix_through_27171 (show checkRows [224426382, 224452590, 224460342, 224482062, 224495166, 224513282, 224526638, 224553816, 224561016, 224582136, 224595726, 224611086, 224624670, 224646414, 224655038, 224681318, 224692958, 224709806, 224720678, 224747868, 224756028, 224782768, 224796364, 224808460, 224820988, 224848184, 224857244, 224883924, 224894164, 224912296, 224923384, 224948104] 27171 224412798 = some 224948104 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_27235 : CheckedPrefix 27235 225473662 :=
  extend_prefix prefix_through_27203 (show checkRows [224957168, 224978928, 224992248, 225010380, 225023196, 225043788, 225051036, 225078246, 225091850, 225109514, 225121874, 225143642, 225151418, 225177018, 225190158, 225207798, 225218678, 225245570, 225253922, 225277250, 225290370, 225303570, 225317182, 225342958, 225352030, 225378814, 225388126, 225405598, 225418270, 225445150, 225453598, 225473662] 27203 224948104 = some 225473662 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_27267 : CheckedPrefix 27267 226000998 :=
  extend_prefix prefix_through_27235 (show checkRows [225486022, 225501574, 225515192, 225542430, 225549662, 225576902, 225590214, 225608358, 225619950, 225641742, 225650310, 225675070, 225687550, 225705070, 225715870, 225737758, 225746830, 225774082, 225787708, 225801436, 225815060, 225841940, 225848900, 225876158, 225886462, 225903166, 225916438, 225943366, 225952326, 225969606, 225983238, 226000998] 27235 225473662 = some 226000998 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_27299 : CheckedPrefix 27299 226540616 :=
  extend_prefix prefix_through_27267 (show checkRows [226013798, 226037558, 226044758, 226072028, 226083692, 226101872, 226114448, 226136248, 226145336, 226172612, 226185636, 226201188, 226210788, 226238068, 226247160, 226274442, 226287330, 226300898, 226312586, 226337762, 226346834, 226373154, 226384066, 226400586, 226414230, 226437582, 226446678, 226467894, 226481526, 226499670, 226513318, 226540616] 27267 226000998 = some 226540616 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_27331 : CheckedPrefix 27331 227069544 :=
  extend_prefix prefix_through_27299 (show checkRows [226546376, 226572468, 226583988, 226601196, 226614844, 226636012, 226644652, 226667284, 226680936, 226699140, 226710060, 226736460, 226745548, 226768348, 226780048, 226794592, 226808248, 226835044, 226843780, 226869476, 226880388, 226895988, 226908912, 226935840, 226943760, 226965600, 226978200, 226996416, 227007936, 227035264, 227042544, 227069544] 27299 226540616 = some 227069544 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_27363 : CheckedPrefix 27363 227596882 :=
  extend_prefix prefix_through_27331 (show checkRows [227083208, 227101424, 227114840, 227131640, 227140088, 227167424, 227181092, 227197892, 227208820, 227234704, 227242264, 227268832, 227282496, 227297072, 227309392, 227334032, 227342768, 227366204, 227377124, 227395340, 227407916, 227433644, 227442476, 227464356, 227476068, 227492628, 227506306, 227533306, 227540218, 227567578, 227581258, 227596882] 27331 227069544 = some 227596882 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_27395 : CheckedPrefix 27395 228129832 :=
  extend_prefix prefix_through_27363 (show checkRows [227610562, 227630722, 227639842, 227667208, 227679608, 227697848, 227706296, 227733296, 227742416, 227768876, 227782562, 227796962, 227809954, 227833414, 227841838, 227865238, 227875894, 227894146, 227907836, 227934884, 227942660, 227964564, 227978256, 227995344, 228008624, 228035504, 228042064, 228063232, 228076800, 228094224, 228107920, 228129832] 27363 227596882 = some 228129832 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_27427 : CheckedPrefix 27427 228665322 :=
  extend_prefix prefix_through_27395 (show checkRows [228138952, 228166348, 228177364, 228195628, 228206508, 228230428, 228239560, 228266488, 228278008, 228290104, 228303544, 228330950, 228340070, 228367478, 228378438, 228396710, 228407270, 228434258, 228443390, 228465318, 228478342, 228493894, 228507602, 228531098, 228538394, 228564186, 228577896, 228594456, 228608152, 228630072, 228637896, 228665322] 27395 228129832 = some 228665322 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_27459 : CheckedPrefix 27459 229197806 :=
  extend_prefix prefix_through_27427 (show checkRows [228679034, 228696794, 228706874, 228734304, 228743376, 228766884, 228778644, 228792564, 228805560, 228832996, 228841572, 228867796, 228877204, 228895492, 228909212, 228934532, 228943676, 228963596, 228977318, 228992990, 229006238, 229033686, 229040886, 229067958, 229081682, 229099982, 229111214, 229130798, 229138478, 229165934, 229179662, 229197806] 27427 228665322 = some 229197806 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_27491 : CheckedPrefix 27491 229734630 :=
  extend_prefix prefix_through_27459 (show checkRows [229208782, 229232314, 229241026, 229267514, 229281242, 229295882, 229309142, 229334002, 229341778, 229367122, 229377682, 229395994, 229408794, 229435854, 229444494, 229463214, 229476950, 229494590, 229507070, 229534548, 229541844, 229569324, 229580124, 229598444, 229612184, 229633128, 229642272, 229669758, 229683486, 229696926, 229707918, 229734630] 27459 229197806 = some 229734630 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_27523 : CheckedPrefix 27523 230268846 :=
  extend_prefix prefix_through_27491 (show checkRows [229743366, 229769394, 229782850, 229796098, 229807858, 229834438, 229843602, 229870738, 229880738, 229898690, 229912440, 229936008, 229945128, 229967128, 229980056, 229997944, 230010088, 230037596, 230043836, 230067836, 230080796, 230099120, 230112876, 230134884, 230144052, 230167632, 230181390, 230199734, 230210486, 230234678, 230242958, 230268846] 27491 229734630 = some 230268846 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_27555 : CheckedPrefix 27555 230800870 :=
  extend_prefix prefix_through_27523 (show checkRows [230280630, 230295270, 230309032, 230336558, 230345198, 230372726, 230383734, 230397990, 230411754, 230436774, 230445222, 230467246, 230481006, 230498958, 230510718, 230538256, 230545168, 230572708, 230586140, 230604500, 230616980, 230635844, 230645024, 230670296, 230683736, 230702096, 230712176, 230739726, 230747406, 230774434, 230787590, 230800870] 27523 230268846 = some 230800870 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_27587 : CheckedPrefix 27587 231340964 :=
  extend_prefix prefix_through_27555 (show checkRows [230814482, 230840402, 230849582, 230872262, 230882246, 230900618, 230914398, 230941278, 230950462, 230971774, 230982454, 231000814, 231014590, 231040690, 231048034, 231075178, 231088618, 231103018, 231115978, 231138018, 231147186, 231170946, 231184734, 231202430, 231211838, 231239418, 231248610, 231276192, 231289952, 231304640, 231317360, 231340964] 27555 230800870 = some 231340964 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_27619 : CheckedPrefix 27619 231882606 :=
  extend_prefix prefix_through_27587 (show checkRows [231348884, 231375840, 231386400, 231403680, 231417472, 231444352, 231452128, 231474200, 231487996, 231506392, 231520190, 231543230, 231550270, 231573922, 231587314, 231605710, 231619174, 231641254, 231650158, 231676294, 231687046, 231705450, 231715450, 231743060, 231751412, 231778452, 231792258, 231804834, 231818626, 231846242, 231855446, 231882606] 27587 231340964 = some 231882606 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_27651 : CheckedPrefix 27651 232410770 :=
  extend_prefix prefix_through_27619 (show checkRows [231893646, 231909846, 231921678, 231948078, 231957278, 231976478, 231989546, 232007962, 232021774, 232045450, 232052794, 232080424, 232092904, 232110904, 232124344, 232146448, 232154176, 232180832, 232193576, 232211288, 232222328, 232249628, 232258268, 232279748, 232293568, 232307392, 232320592, 232348238, 232357454, 232384418, 232393778, 232410770] 27619 231882606 = some 232410770 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_27683 : CheckedPrefix 27683 232955736 :=
  extend_prefix prefix_through_27651 (show checkRows [232424090, 232451742, 232460102, 232482222, 232496046, 232511814, 232525642, 232551658, 232559018, 232586342, 232600172, 232618612, 232628980, 232649060, 232657796, 232685012, 232698844, 232716444, 232727508, 232750476, 232759692, 232787364, 232800964, 232815364, 232826884, 232852420, 232860316, 232887596, 232898604, 232917056, 232930896, 232955736] 27651 232410770 = some 232955736 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_27715 : CheckedPrefix 27715 233489326 :=
  extend_prefix prefix_through_27683 (show checkRows [232964952, 232983768, 232997376, 233014136, 233027976, 233055664, 233062384, 233090074, 233101162, 233118442, 233132002, 233153282, 233162498, 233190194, 233202774, 233218590, 233229630, 233257330, 233266078, 233291638, 233305486, 233320254, 233332122, 233359458, 233368690, 233393770, 233404138, 233422606, 233436430, 233459326, 233468206, 233489326] 27683 232955736 = some 233489326 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_27747 : CheckedPrefix 27747 234028168 :=
  extend_prefix prefix_through_27715 (show checkRows [233501806, 233520282, 233534140, 233561284, 233567044, 233593288, 233606900, 233625380, 233638708, 233660868, 233670108, 233692380, 233706236, 233723084, 233733756, 233758956, 233768196, 233795928, 233807772, 233822220, 233836084, 233863820, 233872532, 233900270, 233910638, 233926478, 233937998, 233965740, 233974444, 233995804, 234009676, 234028168] 27715 233489326 = some 234028168 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_27779 : CheckedPrefix 27779 234573900 :=
  extend_prefix prefix_through_27747 (show checkRows [234040048, 234067796, 234074996, 234102746, 234116618, 234132858, 234146734, 234164014, 234173230, 234200270, 234214148, 234231644, 234242716, 234267356, 234275276, 234303038, 234315638, 234330422, 234344304, 234372070, 234380518, 234404314, 234415418, 234433930, 234447450, 234475222, 234484474, 234504474, 234515994, 234534026, 234546122, 234573900] 27747 234028168 = some 234573900 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_27811 : CheckedPrefix 27811 235112172 :=
  extend_prefix prefix_through_27779 (show checkRows [234581292, 234606924, 234620308, 234636184, 234649384, 234671608, 234680008, 234707008, 234720900, 234738996, 234748500, 234776290, 234785506, 234813298, 234826114, 234839938, 234853834, 234874354, 234883314, 234911112, 234922152, 234940680, 234954580, 234982382, 234990302, 235011950, 235025852, 235041692, 235054172, 235081980, 235089324, 235112172] 27779 234573900 = some 235112172 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_27843 : CheckedPrefix 27843 235651862 :=
  extend_prefix prefix_through_27811 (show checkRows [235125228, 235143372, 235157278, 235179526, 235188166, 235215982, 235227898, 235244698, 235254874, 235282006, 235291278, 235319100, 235332348, 235344828, 235358740, 235386566, 235395830, 235422006, 235431686, 235450238, 235461998, 235487678, 235496954, 235517978, 235531894, 235550434, 235563874, 235586914, 235594082, 235619382, 235633302, 235651862] 27811 235112172 = some 235651862 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_27875 : CheckedPrefix 27875 236193624 :=
  extend_prefix prefix_through_27843 (show checkRows [235665782, 235688054, 235694966, 235722812, 235736500, 235755064, 235766184, 235794034, 235802434, 235825138, 235838314, 235853146, 235867066, 235894522, 235903806, 235929510, 235939014, 235957014, 235970944, 235994624, 236003696, 236025984, 236039916, 236055828, 236069760, 236095800, 236103224, 236130456, 236143128, 236160624, 236171424, 236193624] 27843 235651862 = some 236193624 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_27907 : CheckedPrefix 27907 236739532 :=
  extend_prefix prefix_through_27875 (show checkRows [236202424, 236229784, 236243408, 236261992, 236272232, 236296088, 236305376, 236333258, 236347198, 236359678, 236373358, 236400814, 236408686, 236436408, 236447560, 236466136, 236479312, 236507204, 236516500, 236535604, 236548244, 236565716, 236577812, 236604476, 236611676, 236639576, 236651528, 236669728, 236683552, 236705872, 236715172, 236739532] 27875 236193624 = some 236739532 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_27939 : CheckedPrefix 27939 237276402 :=
  extend_prefix prefix_through_27907 (show checkRows [236753484, 236769396, 236780556, 236804748, 236814044, 236841584, 236854704, 236869584, 236881536, 236909452, 236917732, 236945650, 236956786, 236974866, 236988198, 237012126, 237020670, 237042990, 237056952, 237074760, 237088720, 237114100, 237120148, 237145108, 237159072, 237177692, 237191658, 237213258, 237222474, 237244506, 237258186, 237276402] 27907 236739532 = some 237276402 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_27971 : CheckedPrefix 27971 237827700 :=
  extend_prefix prefix_through_27939 (show checkRows [237286482, 237314422, 237323734, 237351676, 237363628, 237377884, 237391612, 237419558, 237428262, 237454722, 237464802, 237479322, 237493290, 237521242, 237530554, 237552914, 237566354, 237584990, 237596966, 237624470, 237631894, 237659854, 237671854, 237688990, 237702970, 237720634, 237729682, 237757648, 237770320, 237788964, 237800148, 237827700] 27939 237276402 = some 237827700 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_28003 : CheckedPrefix 28003 238373152 :=
  extend_prefix prefix_through_27971 (show checkRows [237835476, 237860896, 237874616, 237889496, 237902360, 237929960, 237939284, 237963224, 237974408, 237993056, 238006208, 238034190, 238042510, 238064014, 238076002, 238093642, 238107634, 238133458, 238140898, 238167650, 238181642, 238196762, 238210758, 238231078, 238240406, 238268402, 238282400, 238299680, 238309280, 238337280, 238345872, 238373152] 27971 237827700 = some 238373152 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_28035 : CheckedPrefix 28035 238911232 :=
  extend_prefix prefix_through_28003 (show checkRows [238387152, 238402080, 238413960, 238437960, 238447272, 238474488, 238485688, 238504360, 238517976, 238545624, 238553016, 238573656, 238586712, 238603632, 238617640, 238645658, 238653114, 238677126, 238691136, 238709816, 238723256, 238744136, 238753424, 238781450, 238791530, 238810214, 238821422, 238849452, 238858668, 238884780, 238898560, 238911232] 28003 238373152 = some 238911232 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_28067 : CheckedPrefix 28067 239459410 :=
  extend_prefix prefix_through_28035 (show checkRows [238924840, 238951152, 238960496, 238985976, 238997176, 239014408, 239026420, 239053468, 239062108, 239083948, 239097556, 239116252, 239130268, 239154304, 239160704, 239188754, 239202778, 239221462, 239234254, 239255854, 239263822, 239291878, 239305906, 239324122, 239334682, 239360182, 239369530, 239392210, 239406226, 239421186, 239435218, 239459410] 28035 238911232 = some 239459410 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_28099 : CheckedPrefix 28099 240011194 :=
  extend_prefix prefix_through_28067 (show checkRows [239468762, 239496830, 239506430, 239525138, 239537458, 239565046, 239574402, 239596842, 239610878, 239626838, 239640638, 239668022, 239674934, 239703014, 239716298, 239732138, 239743274, 239765034, 239774034, 239802120, 239816160, 239834880, 239845904, 239869976, 239879336, 239905256, 239918016, 239932992, 239947008, 239975104, 239983096, 240011194] 28067 239459410 = some 240011194 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_28131 : CheckedPrefix 28131 240553276 :=
  extend_prefix prefix_through_28099 (show checkRows [240022394, 240038522, 240052572, 240080340, 240089700, 240106980, 240119124, 240137808, 240151860, 240179968, 240187456, 240215566, 240227566, 240246306, 240260362, 240282850, 240291250, 240318430, 240331646, 240346334, 240356702, 240384302, 240393374, 240421496, 240435224, 240450224, 240461984, 240487544, 240496888, 240523772, 240534524, 240553276] 28099 240011194 = some 240553276 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_28163 : CheckedPrefix 28163 241105534 :=
  extend_prefix prefix_through_28131 (show checkRows [240566236, 240590344, 240599704, 240620824, 240634888, 240653256, 240666036, 240692676, 240699012, 240726784, 240740854, 240758950, 240773014, 240793750, 240803130, 240827250, 240840810, 240857850, 240869090, 240897240, 240905688, 240933196, 240945256, 240960264, 240974340, 241001700, 241009908, 241037068, 241047308, 241063292, 241077372, 241105534] 28131 240553276 = some 241105534 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_28195 : CheckedPrefix 28195 241650232 :=
  extend_prefix prefix_through_28163 (show checkRows [241114918, 241136758, 241150840, 241169080, 241181128, 241207624, 241215112, 241238632, 241252716, 241271496, 241285582, 241304062, 241313438, 241340114, 241353938, 241371938, 241383202, 241411382, 241418582, 241446764, 241459724, 241474748, 241487996, 241515716, 241524788, 241548944, 241560216, 241579008, 241593088, 241618608, 241627680, 241650232] 28163 241105534 = some 241650232 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_28227 : CheckedPrefix 28227 242195450 :=
  extend_prefix prefix_through_28195 (show checkRows [241661464, 241678744, 241692208, 241720072, 241727432, 241755632, 241769436, 241784412, 241797212, 241819772, 241829168, 241856888, 241870328, 241889132, 241897772, 241925982, 241935382, 241963190, 241977296, 241990256, 242004360, 242027544, 242036948, 242065166, 242075662, 242093614, 242107486, 242133382, 242141446, 242164006, 242176826, 242195450] 28195 241650232 = some 242195450 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_28259 : CheckedPrefix 28259 242746110 :=
  extend_prefix prefix_through_28227 (show checkRows [242209562, 242237790, 242245310, 242268638, 242282750, 242301566, 242314922, 242337506, 242346146, 242370146, 242382242, 242401066, 242412330, 242439630, 242449026, 242476746, 242490210, 242503074, 242516682, 242544282, 242552762, 242577722, 242588922, 242607066, 242619162, 242645910, 242654742, 242677342, 242691454, 242710290, 242724150, 242746110] 28227 242195450 = some 242746110 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_28291 : CheckedPrefix 28291 243300160 :=
  extend_prefix prefix_through_28259 (show checkRows [242753598, 242781322, 242794354, 242813194, 242827322, 242849930, 242857994, 242885010, 242898690, 242917482, 242927722, 242954314, 242962954, 242987146, 243001006, 243014446, 243028582, 243056858, 243066278, 243094556, 243104156, 243121276, 243135160, 243163442, 243172866, 243195490, 243209632, 243225760, 243238048, 243266336, 243273376, 243300160] 28259 242746110 = some 243300160 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_28323 : CheckedPrefix 28323 243849442 :=
  extend_prefix prefix_through_28291 (show checkRows [243313000, 243331860, 243343452, 243366084, 243375444, 243403740, 243417888, 243436752, 243448032, 243470352, 243479504, 243504104, 243517544, 243531368, 243545520, 243573826, 243581890, 243610198, 243620854, 243639726, 243653878, 243680938, 243688858, 243708250, 243722406, 243741282, 243755440, 243783758, 243791182, 243819154, 243830578, 243849442] 28291 243300160 = some 243849442 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_28355 : CheckedPrefix 28355 244401720 :=
  extend_prefix prefix_through_28323 (show checkRows [243863266, 243883666, 243893106, 243919242, 243933402, 243948522, 243959850, 243987450, 243996882, 244024210, 244037890, 244052994, 244063554, 244091190, 244100634, 244127290, 244137658, 244155874, 244169626, 244193914, 244203354, 244226026, 244240198, 244257358, 244270750, 244299098, 244305578, 244333928, 244348072, 244365496, 244379672, 244401720] 28323 243849442 = some 244401720 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_28387 : CheckedPrefix 28387 244951998 :=
  extend_prefix prefix_through_28355 (show checkRows [244410552, 244434852, 244447732, 244465684, 244477012, 244504936, 244514008, 244542008, 244554152, 244568552, 244581632, 244608488, 244617896, 244643676, 244655020, 244671148, 244684908, 244711596, 244721052, 244743652, 244757836, 244776736, 244788892, 244813948, 244820668, 244848668, 244862220, 244881140, 244895316, 244914756, 244923612, 244951998] 28355 244401720 = some 244951998 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_28419 : CheckedPrefix 28419 245503428 :=
  extend_prefix prefix_through_28387 (show checkRows [244965798, 244984722, 244995346, 245019986, 245027474, 245055866, 245070062, 245085182, 245098862, 245126798, 245136262, 245160598, 245171798, 245190730, 245203630, 245232032, 245241464, 245260472, 245272640, 245290432, 245304160, 245332568, 245340136, 245368546, 245382750, 245397150, 245411356, 245434084, 245443300, 245471380, 245484484, 245503428] 28387 244951998 = some 245503428 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_28451 : CheckedPrefix 28451 246058984 :=
  extend_prefix prefix_through_28419 (show checkRows [245512836, 245540868, 245550336, 245578056, 245589576, 245604696, 245618616, 245642016, 245650992, 245679420, 245690788, 245708284, 245722492, 245750924, 245759036, 245779276, 245793492, 245812448, 245826368, 245854806, 245862294, 245885142, 245899362, 245917290, 245930394, 245953146, 245961746, 245990192, 246002288, 246020432, 246031792, 246058984] 28419 245503428 = some 246058984 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_28483 : CheckedPrefix 28483 246609786 :=
  extend_prefix prefix_through_28451 (show checkRows [246068464, 246096112, 246109952, 246122912, 246137136, 246160896, 246169536, 246197656, 246209032, 246227544, 246238992, 246267454, 246276926, 246299694, 246313554, 246332526, 246345446, 246369554, 246376466, 246404466, 246418698, 246437678, 246451274, 246472394, 246480458, 246508934, 246522654, 246539894, 246551158, 246578122, 246587322, 246609786] 28451 246058984 = some 246609786 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_28515 : CheckedPrefix 28515 247161396 :=
  extend_prefix prefix_through_28483 (show checkRows [246624026, 246639146, 246653388, 246681348, 246690836, 246718376, 246727016, 246746008, 246759384, 246787876, 246797368, 246819448, 246832504, 246847816, 246862064, 246890562, 246897762, 246923662, 246937912, 246956908, 246969100, 246991900, 247001400, 247028896, 247043148, 247059276, 247070676, 247095108, 247103748, 247132260, 247146196, 247161396] 28483 246609786 = some 247161396 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_28547 : CheckedPrefix 28547 247721890 :=
  extend_prefix prefix_through_28515 (show checkRows [247175652, 247204168, 247212232, 247238908, 247249468, 247268476, 247281628, 247307548, 247317052, 247336492, 247349900, 247368332, 247382588, 247410464, 247418048, 247446200, 247458416, 247477436, 247490396, 247511420, 247520380, 247548916, 247562416, 247578616, 247590024, 247618564, 247627804, 247653148, 247667356, 247681116, 247693344, 247721890] 28515 247161396 = some 247721890 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_28579 : CheckedPrefix 28579 248279356 :=
  extend_prefix prefix_through_28547 (show checkRows [247730530, 247759078, 247770478, 247788838, 247802614, 247827082, 247836598, 247859438, 247872198, 247890126, 247904166, 247932724, 247938868, 247965232, 247979512, 247998552, 248012376, 248034328, 248043436, 248065276, 248079556, 248098212, 248109636, 248138206, 248147726, 248176298, 248187530, 248202650, 248215898, 248242138, 248250778, 248279356] 28547 247721890 = some 248279356 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_28611 : CheckedPrefix 28611 248829652 :=
  extend_prefix prefix_through_28579 (show checkRows [248290780, 248307100, 248320900, 248349100, 248358604, 248381468, 248395760, 248413328, 248425568, 248450208, 248457824, 248486414, 248500702, 248519710, 248532702, 248550846, 248560374, 248588970, 248603010, 248622074, 248631674, 248659466, 248667602, 248696204, 248710504, 248725752, 248740054, 248768660, 248778132, 248801892, 248813332, 248829652] 28579 248279356 = some 248829652 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_28643 : CheckedPrefix 28643 249393816 :=
  extend_prefix prefix_through_28611 (show checkRows [248843292, 248868492, 248877492, 248899764, 248911860, 248930936, 248944856, 248973474, 248980962, 249009582, 249022582, 249038038, 249052342, 249075142, 249083926, 249112552, 249125992, 249145072, 249154864, 249183494, 249193030, 249217510, 249231586, 249246018, 249260334, 249284874, 249293946, 249320370, 249331762, 249350854, 249365174, 249393816] 28611 248829652 = some 249393816 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_28675 : CheckedPrefix 28675 249949874 :=
  extend_prefix prefix_through_28643 (show checkRows [249401016, 249422520, 249436842, 249455922, 249470242, 249498890, 249506490, 249531042, 249543138, 249562238, 249576564, 249597364, 249606868, 249635524, 249647140, 249665700, 249677156, 249705816, 249714776, 249743438, 249757766, 249769862, 249782882, 249811178, 249820730, 249849398, 249860438, 249878510, 249890798, 249918878, 249928274, 249949874] 28643 249393816 = some 249949874 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_28707 : CheckedPrefix 28707 250501752 :=
  extend_prefix prefix_through_28675 (show checkRows [249963866, 249981026, 249994250, 250017290, 250024906, 250050778, 250065118, 250084234, 250098234, 250121178, 250129362, 250158048, 250171008, 250189728, 250200528, 250227000, 250236552, 250261140, 250275486, 250290782, 250304222, 250332918, 250342482, 250368562, 250378162, 250397278, 250411390, 250440092, 250448540, 250471500, 250485360, 250501752] 28675 249949874 = some 250501752 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_28739 : CheckedPrefix 28739 251067776 :=
  extend_prefix prefix_through_28707 (show checkRows [250516104, 250543284, 250550004, 250578714, 250592538, 250610522, 250622786, 250645754, 250655322, 250681266, 250695370, 250714510, 250725966, 250748286, 250757858, 250786580, 250800524, 250815804, 250829844, 250857300, 250865076, 250893804, 250903788, 250922508, 250935548, 250963736, 250973312, 250992992, 251007328, 251025688, 251040056, 251067776] 28707 250501752 = some 251067776 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_28771 : CheckedPrefix 28771 251625086 :=
  extend_prefix prefix_through_28739 (show checkRows [251075424, 251103424, 251115736, 251131576, 251145944, 251168936, 251178512, 251203856, 251218228, 251234212, 251245212, 251273962, 251283530, 251312282, 251325342, 251340462, 251351694, 251380110, 251389694, 251418452, 251429940, 251449112, 251463224, 251487836, 251496668, 251517548, 251531156, 251549804, 251563244, 251589788, 251596316, 251625086] 28739 251067776 = some 251625086 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_28803 : CheckedPrefix 28803 252184012 :=
  extend_prefix prefix_through_28771 (show checkRows [251639470, 251657686, 251672072, 251695072, 251703712, 251728372, 251742760, 251761480, 251772984, 251800056, 251808696, 251837104, 251849392, 251863792, 251877760, 251903920, 251913512, 251942300, 251953812, 251970228, 251984148, 252012940, 252022536, 252043752, 252057480, 252075960, 252086520, 252114360, 252122040, 252150412, 252164812, 252184012] 28771 251625086 = some 252184012 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_28835 : CheckedPrefix 28835 252741738 :=
  extend_prefix prefix_through_28803 (show checkRows [252197620, 252217348, 252226948, 252255754, 252269002, 252286282, 252297370, 252325522, 252333754, 252362566, 252376972, 252391308, 252405708, 252434524, 252444124, 252467620, 252478020, 252495732, 252510142, 252536062, 252545662, 252568702, 252580462, 252599674, 252614086, 252642562, 252650002, 252676202, 252689514, 252705978, 252719274, 252741738] 28803 252184012 = some 252741738 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_28867 : CheckedPrefix 28867 253305314 :=
  extend_prefix prefix_through_28835 (show checkRows [252751242, 252780078, 252794496, 252813720, 252823512, 252852012, 252859932, 252888774, 252903194, 252918554, 252932976, 252955728, 252965328, 252992464, 253003984, 253022776, 253037200, 253062400, 253070608, 253092784, 253107208, 253126444, 253140520, 253169378, 253176290, 253198970, 253213400, 253232624, 253245424, 253267424, 253276448, 253305314] 28835 252741738 = some 253305314 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_28899 : CheckedPrefix 28899 253863928 :=
  extend_prefix prefix_through_28867 (show checkRows [253317674, 253336918, 253348462, 253377332, 253386932, 253413572, 253428008, 253440008, 253454444, 253482824, 253492448, 253521326, 253532270, 253551518, 253563890, 253591058, 253600242, 253622706, 253634706, 253653962, 253667690, 253692446, 253700078, 253728630, 253742550, 253761810, 253776256, 253799368, 253807432, 253832632, 253847080, 253863928] 28867 253305314 = some 253863928 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_28931 : CheckedPrefix 28931 254429838 :=
  extend_prefix prefix_through_28899 (show checkRows [253874808, 253903708, 253913340, 253938108, 253952556, 253967276, 253981484, 254010044, 254018684, 254047592, 254057336, 254075728, 254088976, 254116864, 254126224, 254149352, 254163808, 254179360, 254193040, 254219220, 254226900, 254255820, 254270280, 254288880, 254301264, 254322384, 254332020, 254360946, 254375282, 254394566, 254405046, 254429838] 28899 253863928 = some 254429838 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_28963 : CheckedPrefix 28963 254996032 :=
  extend_prefix prefix_through_28931 (show checkRows [254439478, 254468410, 254481082, 254496490, 254510954, 254538350, 254545838, 254574062, 254585630, 254603150, 254617094, 254645654, 254655158, 254674982, 254689062, 254708358, 254722830, 254751778, 254759458, 254784418, 254795458, 254814754, 254828734, 254851894, 254860966, 254888642, 254903120, 254919584, 254931104, 254960064, 254969712, 254996032] 28931 254429838 = some 254996032 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_28995 : CheckedPrefix 28995 255552050 :=
  extend_prefix prefix_through_28963 (show checkRows [255009376, 255024816, 255037224, 255065760, 255074720, 255103140, 255114724, 255132868, 255147352, 255172180, 255180940, 255202540, 255217020, 255234828, 255249316, 255278294, 255284630, 255313142, 255327254, 255346574, 255361062, 255380262, 255389922, 255413922, 255428414, 255447734, 255458390, 255486782, 255496382, 255524930, 255536594, 255552050] 28963 254996032 = some 255552050 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_29027 : CheckedPrefix 29027 256127100 :=
  extend_prefix prefix_through_28995 (show checkRows [255565210, 255593830, 255603442, 255631778, 255642978, 255659538, 255673170, 255698514, 255708178, 255731378, 255745880, 255763400, 255775496, 255804504, 255812232, 255840744, 255855248, 255873536, 255887792, 255907664, 255916304, 255945320, 255958500, 255976676, 255988276, 256017296, 256025576, 256054598, 256069094, 256084214, 256098074, 256127100] 28995 255552050 = some 256127100 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_29059 : CheckedPrefix 29059 256687600 :=
  extend_prefix prefix_through_29027 (show checkRows [256136380, 256156540, 256168148, 256187500, 256201180, 256230212, 256239884, 256263108, 256274628, 256293984, 256308502, 256337062, 256344102, 256372774, 256386166, 256402726, 256416870, 256439334, 256448718, 256476798, 256491318, 256509798, 256519638, 256544478, 256554126, 256581454, 256595710, 256609918, 256624382, 256649246, 256658542, 256687600] 29027 256127100 = some 256687600 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_29091 : CheckedPrefix 29091 257250260 :=
  extend_prefix prefix_through_29059 (show checkRows [256699216, 256718584, 256731784, 256760846, 256769102, 256792350, 256806882, 256826258, 256839362, 256867682, 256874594, 256899506, 256913234, 256930834, 256945370, 256968610, 256978298, 257007374, 257019254, 257038586, 257050202, 257077034, 257086394, 257115122, 257128322, 257141570, 257156112, 257182096, 257191696, 257219236, 257230868, 257250260] 29059 256687600 = some 257250260 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_29123 : CheckedPrefix 29123 257820564 :=
  extend_prefix prefix_through_29091 (show checkRows [257262716, 257291144, 257300072, 257320312, 257334856, 257353576, 257368124, 257393060, 257400740, 257429840, 257444390, 257463398, 257476966, 257500246, 257507806, 257534662, 257548414, 257567134, 257578334, 257606726, 257616422, 257641370, 257655926, 257671430, 257685430, 257711890, 257721130, 257749426, 257758642, 257776882, 257791442, 257820564] 29091 257250260 = some 257820564 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_29155 : CheckedPrefix 29155 258383478 :=
  extend_prefix prefix_through_29123 (show checkRows [257830260, 257853460, 257868022, 257883574, 257896774, 257925902, 257933662, 257962792, 257977356, 257995068, 258007548, 258030852, 258040548, 258069684, 258083380, 258101020, 258112060, 258135820, 258145528, 258174328, 258188896, 258203680, 258216208, 258245354, 258253658, 258282422, 258292822, 258311542, 258326102, 258355254, 258364662, 258383478] 29123 257820564 = some 258383478 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_29187 : CheckedPrefix 29187 258948356 :=
  extend_prefix prefix_through_29155 (show checkRows [258397590, 258417026, 258431306, 258458210, 258465986, 258492386, 258504878, 258524318, 258538222, 258560254, 258569974, 258599140, 258613716, 258630348, 258642012, 258670212, 258677892, 258707064, 258721120, 258736640, 258749120, 258777956, 258787676, 258816854, 258828518, 258847558, 258862148, 258884828, 258894044, 258915548, 258930140, 258948356] 29155 258383478 = some 258948356 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_29219 : CheckedPrefix 29219 259523216 :=
  extend_prefix prefix_through_29187 (show checkRows [258962948, 258990148, 258996772, 259025962, 259040042, 259058906, 259072166, 259095518, 259105238, 259129430, 259142894, 259162358, 259173878, 259203078, 259212438, 259238646, 259251078, 259264998, 259278726, 259307932, 259317660, 259346868, 259357956, 259373220, 259387476, 259416336, 259426056, 259449424, 259462544, 259482020, 259494536, 259523216] 29187 258948356 = some 259523216 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_29251 : CheckedPrefix 29251 260092010 :=
  extend_prefix prefix_through_29219 (show checkRows [259530992, 259560212, 259574036, 259592276, 259605716, 259625636, 259635376, 259661936, 259676548, 259696032, 259707264, 259736494, 259744558, 259770958, 259785218, 259800802, 259815418, 259842250, 259851090, 259876146, 259886898, 259905366, 259919986, 259949228, 259958972, 259982364, 259994892, 260014388, 260028980, 260055560, 260062760, 260092010] 29219 259523216 = some 260092010 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_29283 : CheckedPrefix 29283 260654668 :=
  extend_prefix prefix_through_29251 (show checkRows [260106290, 260122922, 260137548, 260160948, 260170100, 260197620, 260212248, 260231748, 260240388, 260268612, 260278364, 260305364, 260319284, 260334884, 260349516, 260373708, 260383428, 260412696, 260424400, 260442120, 260456752, 260485552, 260493232, 260516632, 260530120, 260549632, 260564270, 260590406, 260598086, 260622374, 260635684, 260654668] 29251 260092010 = some 260654668 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_29315 : CheckedPrefix 29315 261227878 :=
  extend_prefix prefix_through_29283 (show checkRows [260669308, 260692732, 260702488, 260731774, 260744302, 260762302, 260773502, 260801054, 260810814, 260837434, 260851834, 260864794, 260879434, 260908730, 260917946, 260946810, 260958490, 260978022, 260989110, 261018412, 261027052, 261050492, 261065144, 261084680, 261098440, 261122776, 261130584, 261159894, 261174486, 261194022, 261208678, 261227878] 29283 260654668 = some 261227878 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_29347 : CheckedPrefix 29347 261802048 :=
  extend_prefix prefix_through_29315 (show checkRows [261236230, 261263986, 261278402, 261297218, 261308930, 261337874, 261347594, 261371954, 261386614, 261400694, 261413294, 261442620, 261451452, 261480432, 261490464, 261510012, 261524676, 261554008, 261563784, 261587248, 261601072, 261616192, 261630860, 261660198, 261667974, 261693894, 261707686, 261727246, 261739726, 261763198, 261772702, 261802048] 29315 261227878 = some 261802048 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_29379 : CheckedPrefix 29379 262367340 :=
  extend_prefix prefix_through_29347 (show checkRows [261814368, 261833916, 261845636, 261870752, 261880528, 261909536, 261923072, 261937760, 261952000, 261980380, 261988732, 262013692, 262025404, 262044976, 262059328, 262088690, 262098474, 262118586, 262133268, 262151268, 262165948, 262194592, 262201632, 262229704, 262242280, 262261860, 262275756, 262298756, 262307972, 262336308, 262350564, 262367340] 29347 261802048 = some 262367340 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_29411 : CheckedPrefix 29411 262945502 :=
  extend_prefix prefix_through_29379 (show checkRows [262378092, 262404792, 262414304, 262443686, 262458374, 262474022, 262486610, 262515996, 262525356, 262554744, 262566496, 262585696, 262598976, 262619712, 262628952, 262652464, 262667160, 262686200, 262700898, 262730296, 262737016, 262766416, 262780816, 262798636, 262813336, 262836856, 262845592, 262870792, 262885480, 262905084, 262916092, 262945502] 29379 262367340 = some 262945502 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_29443 : CheckedPrefix 29443 263520122 :=
  extend_prefix prefix_through_29411 (show checkRows [262954574, 262983482, 262994882, 263009858, 263024562, 263052678, 263062482, 263088402, 263100162, 263116938, 263131290, 263160712, 263170504, 263191704, 263206416, 263224848, 263237448, 263266876, 263274652, 263302516, 263316052, 263335672, 263350388, 263369876, 263378756, 263408192, 263422512, 263442132, 263453396, 263482280, 263490680, 263520122] 29411 262945502 = some 263520122 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_29475 : CheckedPrefix 29475 264084910 :=
  extend_prefix prefix_through_29443 (show checkRows [263533946, 263548346, 263563068, 263589828, 263599620, 263624820, 263635620, 263655252, 263669508, 263698960, 263708776, 263731624, 263744200, 263763820, 263776060, 263805100, 263812940, 263840652, 263855382, 263871222, 263885334, 263908294, 263918110, 263947126, 263961478, 263978038, 263988118, 264015310, 264025102, 264054574, 264069310, 264084910] 29443 263520122 = some 264084910 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_29507 : CheckedPrefix 29507 264664114 :=
  extend_prefix prefix_through_29475 (show checkRows [264099646, 264124906, 264134154, 264162874, 264173434, 264192394, 264207134, 264236616, 264244392, 264267976, 264282056, 264301712, 264315536, 264344192, 264352048, 264374968, 264389368, 264408184, 264422930, 264445074, 264454898, 264482114, 264494462, 264514126, 264525726, 264555226, 264564106, 264593266, 264607986, 264621426, 264636178, 264664114] 29475 264084910 = some 264664114 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_29539 : CheckedPrefix 29539 265241718 :=
  extend_prefix prefix_through_29507 (show checkRows [264673946, 264702150, 264712998, 264732654, 264744174, 264770994, 264780830, 264804438, 264818790, 264838466, 264853224, 264878520, 264886200, 264915112, 264929336, 264947480, 264960680, 264984280, 264992056, 265021582, 265036342, 265054774, 265066582, 265096112, 265105440, 265130748, 265145514, 265159754, 265173194, 265202730, 265212558, 265241718] 29507 264664114 = some 265241718 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_29571 : CheckedPrefix 29571 265808490 :=
  extend_prefix prefix_through_29539 (show checkRows [265251798, 265270950, 265285720, 265314280, 265324120, 265346440, 265358920, 265375552, 265389984, 265417248, 265425088, 265453592, 265468360, 265488060, 265500720, 265523248, 265533088, 265559948, 265574726, 265593982, 265605790, 265630270, 265639342, 265665838, 265679806, 265695358, 265710140, 265739706, 265747386, 265776954, 265788778, 265808490] 29539 265241718 = some 265808490 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_29603 : CheckedPrefix 29603 266387714 :=
  extend_prefix prefix_through_29571 (show checkRows [265823274, 265852846, 265862206, 265880926, 265895710, 265915426, 265929550, 265956430, 265963598, 265993178, 266005850, 266024426, 266038874, 266061914, 266071774, 266101360, 266114992, 266131888, 266142608, 266171840, 266181632, 266210832, 266225628, 266241404, 266254004, 266281844, 266291708, 266321306, 266332826, 266348666, 266362346, 266387714] 29571 265808490 = some 266387714 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_29635 : CheckedPrefix 29635 266962460 :=
  extend_prefix prefix_through_29603 (show checkRows [266397578, 266420378, 266434938, 266454258, 266469058, 266497618, 266504242, 266533852, 266547292, 266567032, 266579704, 266603392, 266613248, 266638628, 266653128, 266672856, 266684696, 266712740, 266722612, 266749532, 266761676, 266777276, 266792088, 266818296, 266828160, 266857788, 266869636, 266885380, 266900164, 266929796, 266938756, 266962460] 29603 266387714 = some 266962460 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_29667 : CheckedPrefix 29667 267533114 :=
  extend_prefix prefix_through_29635 (show checkRows [266976740, 266995748, 267007844, 267037100, 267044012, 267073652, 267088472, 267107672, 267122492, 267140972, 267150692, 267179028, 267192852, 267212616, 267224456, 267253760, 267262208, 267289568, 267304394, 267320186, 267333626, 267362606, 267372490, 267396466, 267408322, 267428094, 267442924, 267472586, 267482378, 267504650, 267516314, 267533114] 29635 266962460 = some 267533114 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_29699 : CheckedPrefix 29699 268120952 :=
  extend_prefix prefix_through_29667 (show checkRows [267547946, 267577614, 267585006, 267614676, 267629508, 267646356, 267660756, 267684476, 267694364, 267723480, 267736080, 267754320, 267764304, 267793476, 267802692, 267832374, 267846774, 267862598, 267877440, 267902880, 267912768, 267939748, 267951620, 267971408, 267985088, 268013468, 268021868, 268045620, 268059956, 268078676, 268093016, 268120952] 29667 267533114 = some 268120952 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_29731 : CheckedPrefix 29731 268695960 :=
  extend_prefix prefix_through_29699 (show checkRows [268128152, 268153604, 268168454, 268188254, 268202606, 268224494, 268234394, 268263554, 268276274, 268296074, 268307954, 268333874, 268343762, 268372742, 268387338, 268400874, 268413546, 268443262, 268452334, 268481678, 268493550, 268513362, 268524882, 268554604, 268564508, 268586908, 268601516, 268621280, 268636128, 268660608, 268668528, 268695960] 29699 268120952 = some 268695960 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_29763 : CheckedPrefix 29763 269274758 :=
  extend_prefix prefix_through_29731 (show checkRows [268710824, 268727464, 268742330, 268764794, 268773146, 268802526, 268817394, 268836314, 268848202, 268877942, 268887854, 268913306, 268925786, 268941626, 268956254, 268985654, 268995158, 269024418, 269034018, 269053338, 269068210, 269097962, 269107034, 269128634, 269143082, 269158634, 269173512, 269203270, 269210950, 269240710, 269254922, 269274758] 29731 268695960 = some 269274758 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_29795 : CheckedPrefix 29795 269853020 :=
  extend_prefix prefix_through_29763 (show checkRows [269287502, 269311310, 269320110, 269347854, 269362494, 269382338, 269393282, 269418794, 269428706, 269456894, 269471780, 269487620, 269502500, 269529560, 269538056, 269567432, 269579336, 269599172, 269614062, 269640270, 269649486, 269668494, 269683054, 269702910, 269716430, 269746218, 269754138, 269782968, 269795064, 269814924, 269829820, 269853020] 29763 269274758 = some 269853020 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_29827 : CheckedPrefix 29827 270432460 :=
  extend_prefix prefix_through_29795 (show checkRows [269862140, 269891496, 269906032, 269921152, 269932992, 269961024, 269970956, 270000758, 270015658, 270031546, 270044314, 270073354, 270082858, 270110362, 270121162, 270139954, 270154290, 270179838, 270189774, 270213006, 270227910, 270247782, 270261798, 270291616, 270298336, 270325436, 270338396, 270358276, 270373124, 270396964, 270406900, 270432460] 29795 269853020 = some 270432460 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_29859 : CheckedPrefix 29859 271011204 :=
  extend_prefix prefix_through_29827 (show checkRows [270447372, 270466812, 270478044, 270506556, 270515516, 270545348, 270558128, 270571952, 270586868, 270616704, 270626648, 270655872, 270667776, 270684240, 270698772, 270725892, 270735828, 270759012, 270773934, 270793830, 270805350, 270833610, 270841530, 270871380, 270885396, 270904476, 270917236, 270937684, 270947604, 270976980, 270991908, 271011204] 29827 270432460 = some 271011204 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_29891 : CheckedPrefix 29891 271594652 :=
  extend_prefix prefix_through_29859 (show checkRows [271023140, 271050692, 271059116, 271088978, 271103906, 271118306, 271132994, 271162860, 271172220, 271196220, 271207644, 271227552, 271242480, 271272352, 271281520, 271305320, 271316840, 271335848, 271350786, 271380664, 271388536, 271418416, 271433068, 271450132, 271464532, 271487716, 271497060, 271520820, 271535732, 271555172, 271565252, 271594652] 29859 271011204 = some 271594652 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_29923 : CheckedPrefix 29923 272180648 :=
  extend_prefix prefix_through_29891 (show checkRows [271604220, 271633768, 271648714, 271664650, 271679050, 271704670, 271713670, 271742510, 271753070, 271773002, 271787952, 271816080, 271824528, 271848448, 271862596, 271882528, 271897480, 271924660, 271932628, 271958260, 271973212, 271991308, 272006264, 272029304, 272039240, 272069156, 272081972, 272101916, 272112156, 272142076, 272152048, 272180648] 29891 271594652 = some 272180648 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_29955 : CheckedPrefix 29955 272753464 :=
  extend_prefix prefix_through_29923 (show checkRows [272195608, 272208568, 272222368, 272252294, 272261702, 272291458, 272302978, 272321098, 272333914, 272363002, 272372974, 272396918, 272411878, 272430630, 272445598, 272468782, 272476750, 272506234, 272519834, 272539778, 272553890, 272577186, 272585106, 272615052, 272630024, 272649560, 272661520, 272690920, 272700136, 272723416, 272737496, 272753464] 29923 272180648 = some 272753464 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_29987 : CheckedPrefix 29987 273343634 :=
  extend_prefix prefix_through_29955 (show checkRows [272768440, 272797336, 272807320, 272837278, 272847454, 272867422, 272882122, 272910166, 272919206, 272941286, 272956268, 272973380, 272988356, 273017000, 273024776, 273051656, 273066272, 273085856, 273098696, 273120296, 273130280, 273159260, 273173084, 273193064, 273205048, 273230740, 273240172, 273270154, 273285130, 273301114, 273313994, 273343634] 29955 272753464 = some 273343634 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_30019 : CheckedPrefix 30019 273927132 :=
  extend_prefix prefix_through_29987 (show checkRows [273351698, 273381686, 273393678, 273412110, 273426366, 273455934, 273465930, 273486474, 273501470, 273519470, 273534134, 273563774, 273571774, 273600178, 273613030, 273632614, 273646438, 273668966, 273678962, 273708122, 273721322, 273738458, 273750458, 273780468, 273790068, 273820080, 273834696, 273849480, 273862152, 273889848, 273899852, 273927132] 29987 273343634 = some 273927132 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_30051 : CheckedPrefix 30051 274506626 :=
  extend_prefix prefix_through_30019 (show checkRows [273938364, 273958376, 273972488, 273998216, 274008152, 274032152, 274047164, 274067180, 274082192, 274112220, 274117980, 274147444, 274162452, 274181772, 274196788, 274220812, 274230820, 274256524, 274270868, 274288148, 274300148, 274327448, 274337456, 274365176, 274377272, 274393288, 274408048, 274438094, 274448078, 274477778, 274489778, 274506626] 30019 273927132 = some 274506626 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_30083 : CheckedPrefix 30083 275097144 :=
  extend_prefix prefix_through_30051 (show checkRows [274520266, 274549546, 274559562, 274583602, 274596658, 274616146, 274628242, 274658300, 274666268, 274695000, 274710030, 274728230, 274743254, 274763846, 274773866, 274803546, 274818578, 274837010, 274848530, 274878600, 274887144, 274914024, 274927684, 274943684, 274958372, 274986848, 274996856, 275022632, 275034408, 275053848, 275067576, 275097144] 30051 274506626 = some 275097144 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_30115 : CheckedPrefix 30115 275679808 :=
  extend_prefix prefix_through_30083 (show checkRows [275106648, 275128488, 275141340, 275161392, 275176432, 275206520, 275213944, 275244034, 275259078, 275276262, 275290902, 275313078, 275321718, 275351814, 275366614, 275386270, 275396350, 275425450, 275435082, 275465184, 275479744, 275495728, 275510780, 275531900, 275541116, 275571224, 275583264, 275603336, 275618376, 275648488, 275657056, 275679808] 30083 275097144 = some 275679808 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_30147 : CheckedPrefix 30147 276265644 :=
  extend_prefix prefix_through_30115 (show checkRows [275694864, 275714940, 275728260, 275758378, 275766378, 275790138, 275805198, 275825274, 275839418, 275863418, 275873458, 275902898, 275915762, 275933802, 275945242, 275974306, 275984026, 276014158, 276027118, 276040558, 276055622, 276085758, 276095802, 276125940, 276136820, 276155636, 276168548, 276197948, 276207932, 276232044, 276247116, 276265644] 30115 275679808 = some 276265644 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_30179 : CheckedPrefix 30179 276853782 :=
  extend_prefix prefix_through_30147 (show checkRows [276280716, 276305772, 276313692, 276341092, 276356164, 276374380, 276389456, 276412784, 276421376, 276450912, 276465088, 276485176, 276495928, 276526088, 276535208, 276560048, 276575128, 276591208, 276606290, 276636050, 276646082, 276676250, 276686570, 276706282, 276720538, 276745738, 276755490, 276777890, 276791970, 276809178, 276823998, 276853782] 30147 276265644 = some 276853782 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_30211 : CheckedPrefix 30211 277444622 :=
  extend_prefix prefix_through_30179 (show checkRows [276861814, 276891994, 276907084, 276927204, 276938964, 276963108, 276972180, 277002366, 277017458, 277036834, 277048906, 277073314, 277082530, 277112338, 277126918, 277141318, 277156414, 277186610, 277195226, 277221626, 277233626, 277253758, 277268858, 277299060, 277309116, 277329804, 277343524, 277363660, 277378508, 277406924, 277414412, 277444622] 30179 276853782 = some 277444622 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_30243 : CheckedPrefix 30243 278028618 :=
  extend_prefix prefix_through_30211 (show checkRows [277456430, 277476518, 277491624, 277515792, 277525856, 277552256, 277566816, 277584072, 277596152, 277625684, 277635188, 277665410, 277680514, 277694914, 277707010, 277736890, 277746010, 277773226, 277785314, 277805462, 277820574, 277846446, 277856522, 277880706, 277895822, 277915978, 277929922, 277957402, 277964314, 277994554, 278009674, 278028618] 30211 277444622 = some 278028618 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_30275 : CheckedPrefix 30275 278617176 :=
  extend_prefix prefix_through_30243 (show checkRows [278043738, 278066794, 278076734, 278101598, 278115854, 278136014, 278147014, 278174782, 278184862, 278215114, 278228074, 278244202, 278258602, 278288398, 278298238, 278328496, 278339760, 278355360, 278370490, 278400130, 278409346, 278433554, 278448242, 278467034, 278479178, 278509446, 278517510, 278547780, 278561220, 278581400, 278596536, 278617176] 30243 278028618 = some 278617176 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_30307 : CheckedPrefix 30307 279207020 :=
  extend_prefix prefix_through_30275 (show checkRows [278626920, 278653032, 278668170, 278688354, 278700450, 278730342, 278738910, 278766430, 278781214, 278797342, 278811670, 278840950, 278851030, 278876986, 278888122, 278907394, 278922538, 278952830, 278961470, 278985086, 278998046, 279018242, 279033390, 279062910, 279070910, 279100862, 279115766, 279131318, 279146454, 279166614, 279176714, 279207020] 30275 278617176 = some 279207020 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_30339 : CheckedPrefix 30339 279794164 :=
  extend_prefix prefix_through_30307 (show checkRows [279222172, 279242376, 279252744, 279281256, 279291336, 279321648, 279336124, 279351580, 279364060, 279389260, 279398980, 279429298, 279441394, 279461590, 279476750, 279507072, 279515280, 279539520, 279554368, 279572728, 279586936, 279614920, 279622984, 279648940, 279664104, 279684324, 279698940, 279723204, 279733188, 279762184, 279773944, 279794164] 30307 279207020 = some 279794164 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_30371 : CheckedPrefix 30371 280389276 :=
  extend_prefix prefix_through_30339 (show checkRows [279805684, 279836024, 279845336, 279874064, 279889232, 279902288, 279917460, 279947806, 279957886, 279984286, 279996406, 280016206, 280029166, 280059154, 280069270, 280091638, 280106814, 280127046, 280141830, 280167846, 280174886, 280204838, 280218086, 280237574, 280252754, 280277042, 280285682, 280316048, 280329872, 280349632, 280361776, 280389276] 30339 279794164 = some 280389276 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_30403 : CheckedPrefix 30403 280981504 :=
  extend_prefix prefix_through_30371 (show checkRows [280399396, 280425424, 280440610, 280456810, 280471994, 280501514, 280511354, 280539930, 280550010, 280567290, 280581090, 280610130, 280620210, 280643874, 280659066, 280676418, 280691258, 280721646, 280729742, 280760132, 280774692, 280793052, 280805004, 280829316, 280838788, 280868804, 280884002, 280904266, 280915786, 280940986, 280951102, 280981504] 30371 280389276 = some 280981504 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_30435 : CheckedPrefix 30435 281567604 :=
  extend_prefix prefix_through_30403 (show checkRows [280995304, 281011512, 281026032, 281054088, 281062728, 281092444, 281104604, 281124044, 281139248, 281167856, 281177648, 281196368, 281211568, 281231844, 281246760, 281275560, 281283048, 281312392, 281324872, 281345152, 281360360, 281384680, 281393880, 281424306, 281439518, 281456150, 281467542, 281497972, 281508084, 281536164, 281551380, 281567604] 30403 280981504 = some 281567604 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_30467 : CheckedPrefix 30467 282165136 :=
  extend_prefix prefix_through_30435 (show checkRows [281580636, 281608296, 281617800, 281647680, 281659840, 281679712, 281694412, 281720500, 281730244, 281754596, 281768636, 281787644, 281801404, 281831852, 281838572, 281868164, 281882684, 281902984, 281918210, 281942570, 281952506, 281977130, 281992106, 282008906, 282021082, 282051094, 282061246, 282090926, 282103214, 282119438, 282134670, 282165136] 30435 281567604 = some 282165136 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_30499 : CheckedPrefix 30499 282758170 :=
  extend_prefix prefix_through_30467 (show checkRows [282175288, 282205756, 282216796, 282234196, 282248212, 282277672, 282287824, 282310704, 282325104, 282345420, 282358440, 282387840, 282395904, 282421824, 282437064, 282457368, 282472608, 282491616, 282501776, 282531512, 282546200, 282566524, 282578716, 282609206, 282617126, 282647618, 282662594, 282677858, 282693090, 282723586, 282732034, 282758170] 30467 282165136 = some 282758170 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_30531 : CheckedPrefix 30531 283347898 :=
  extend_prefix prefix_through_30499 (show checkRows [282770170, 282790498, 282805498, 282832178, 282841778, 282866178, 282879246, 282899582, 282914254, 282944762, 282952826, 282980978, 282996226, 283013650, 283026610, 283049522, 283059690, 283090206, 283105464, 283125804, 283136172, 283165344, 283175516, 283205676, 283219740, 283234140, 283249402, 283275274, 283285258, 283315786, 283327546, 283347898] 30499 282758170 = some 283347898 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_30563 : CheckedPrefix 30563 283948184 :=
  extend_prefix prefix_through_30531 (show checkRows [283362234, 283391142, 283399854, 283423374, 283437214, 283455358, 283470626, 283501164, 283509292, 283535464, 283550734, 283571094, 283585526, 283609206, 283619382, 283647142, 283660222, 283679358, 283690398, 283720590, 283730094, 283760646, 283775922, 283789746, 283805022, 283835578, 283844818, 283875376, 283887536, 283907456, 283919984, 283948184] 30531 283347898 = some 283948184 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_30595 : CheckedPrefix 30595 284538778 :=
  extend_prefix prefix_through_30563 (show checkRows [283958336, 283982784, 283996224, 284015672, 284030952, 284054712, 284062856, 284091800, 284107084, 284126740, 284142026, 284166466, 284174530, 284205106, 284220394, 284240778, 284251818, 284281770, 284291958, 284316534, 284331822, 284348126, 284363006, 284393102, 284403294, 284431374, 284440878, 284459238, 284474470, 284505062, 284515258, 284538778] 30563 283948184 = some 284538778 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_30627 : CheckedPrefix 30627 285129298 :=
  extend_prefix prefix_through_30595 (show checkRows [284554074, 284570634, 284585932, 284615668, 284623348, 284653448, 284666168, 284686368, 284699472, 284723952, 284734152, 284764392, 284779688, 284798912, 284811152, 284837384, 284847584, 284874204, 284889510, 284904486, 284919270, 284948070, 284956818, 284986914, 284999154, 285019106, 285034106, 285064346, 285073306, 285094306, 285109618, 285129298] 30595 284538778 = some 285129298 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_30659 : CheckedPrefix 30659 285730828 :=
  extend_prefix prefix_through_30627 (show checkRows [285142258, 285172498, 285180658, 285211288, 285224392, 285244812, 285258956, 285281196, 285290700, 285321336, 285336654, 285354150, 285366374, 285394646, 285404858, 285435500, 285450404, 285466676, 285478556, 285507572, 285517780, 285548428, 285560668, 285579868, 285594844, 285620044, 285629404, 285653924, 285669220, 285687780, 285703108, 285730828] 30627 285129298 = some 285730828 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_30691 : CheckedPrefix 30691 286328452 :=
  extend_prefix prefix_through_30659 (show checkRows [285737740, 285768400, 285783730, 285804166, 285819494, 285844022, 285853670, 285877862, 285890662, 285911106, 285923370, 285954040, 285964120, 285993928, 286007032, 286023352, 286038688, 286069364, 286079588, 286107468, 286118604, 286136100, 286150268, 286180388, 286190612, 286212500, 286227548, 286247516, 286260572, 286291260, 286298460, 286328452] 30659 285730828 = some 286328452 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_30723 : CheckedPrefix 30723 286919590 :=
  extend_prefix prefix_through_30691 (show checkRows [286343796, 286362660, 286377756, 286398780, 286409004, 286439700, 286455048, 286475460, 286487700, 286515600, 286523664, 286554366, 286568766, 286584254, 286598414, 286629120, 286639344, 286664784, 286676592, 286696304, 286710224, 286740936, 286751172, 286775740, 286788892, 286809364, 286824722, 286851218, 286859410, 286889110, 286904470, 286919590] 30691 286328452 = some 286919590 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_30755 : CheckedPrefix 30755 287520596 :=
  extend_prefix prefix_through_30723 (show checkRows [286934950, 286959510, 286969734, 287000460, 287015068, 287035552, 287046064, 287076328, 287085736, 287115976, 287129836, 287146204, 287160540, 287186880, 287196816, 287226976, 287238624, 287259116, 287273660, 287303900, 287312540, 287332700, 287348072, 287367944, 287383316, 287413652, 287421652, 287446732, 287461612, 287480620, 287495996, 287520596] 30723 286919590 = some 287520596 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_30787 : CheckedPrefix 30787 288122502 :=
  extend_prefix prefix_through_30755 (show checkRows [287529876, 287560632, 287572800, 287593304, 287605592, 287634716, 287644964, 287675726, 287691106, 287705122, 287720504, 287748464, 287758704, 287788384, 287799904, 287818768, 287831872, 287862644, 287872412, 287897012, 287912396, 287932912, 287946892, 287973268, 287981044, 288011824, 288027214, 288047014, 288060838, 288084758, 288093542, 288122502] 30755 287520596 = some 288122502 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_30819 : CheckedPrefix 30819 288720540 :=
  extend_prefix prefix_through_30787 (show checkRows [288137454, 288156054, 288168366, 288198366, 288208622, 288234206, 288249342, 288265758, 288281154, 288308082, 288317826, 288346986, 288356586, 288377118, 288392518, 288423320, 288432920, 288456920, 288472040, 288489536, 288504936, 288535744, 288543232, 288571232, 288586636, 288607176, 288619776, 288644424, 288654600, 288685416, 288699996, 288720540] 30787 288122502 = some 288720540 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_30851 : CheckedPrefix 30851 289320656 :=
  extend_prefix prefix_through_30819 (show checkRows [288732156, 288756348, 288765668, 288794108, 288809516, 288825836, 288841248, 288870984, 288879768, 288910596, 288922924, 288942916, 288957636, 288985656, 288995916, 289017036, 289031244, 289050684, 289065180, 289096018, 289104210, 289135050, 289148262, 289167798, 289181798, 289205558, 289215542, 289245998, 289261358, 289277486, 289289806, 289320656] 30819 288720540 = some 289320656 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_30883 : CheckedPrefix 30883 289925000 :=
  extend_prefix prefix_through_30851 (show checkRows [289330928, 289361780, 289377206, 289391286, 289403382, 289433658, 289443594, 289474452, 289486788, 289507200, 289521432, 289547880, 289558152, 289582840, 289596040, 289616616, 289632048, 289662916, 289669972, 289700842, 289715306, 289735306, 289750342, 289771942, 289781782, 289805782, 289821220, 289841092, 289853380, 289884260, 289894552, 289925000] 30851 289320656 = some 289925000 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_30915 : CheckedPrefix 30915 290517138 :=
  extend_prefix prefix_through_30883 (show checkRows [289938224, 289953904, 289969346, 289999706, 290008346, 290035802, 290048154, 290065794, 290081238, 290112130, 290121850, 290145754, 290161194, 290181786, 290195022, 290222582, 290230742, 290259254, 290274704, 290295304, 290310752, 290331920, 290341520, 290371400, 290386852, 290407456, 290418656, 290449566, 290458014, 290487282, 290500722, 290517138] 30883 289925000 = some 290517138 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_30947 : CheckedPrefix 30947 291124106 :=
  extend_prefix prefix_through_30915 (show checkRows [290532218, 290562374, 290572678, 290599138, 290611490, 290630210, 290645670, 290674502, 290684798, 290709518, 290722490, 290741210, 290756666, 290787242, 290795482, 290826412, 290839372, 290857012, 290872478, 290896062, 290906366, 290937302, 290952242, 290972866, 290982082, 291013022, 291023282, 291050162, 291065618, 291082114, 291097586, 291124106] 30915 290517138 = some 291124106 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_30979 : CheckedPrefix 30979 291728712 :=
  extend_prefix prefix_through_30947 (show checkRows [291134418, 291165366, 291177726, 291197166, 291212142, 291240702, 291248622, 291272622, 291287742, 291307134, 291321918, 291352422, 291360486, 291387018, 291402250, 291422890, 291438370, 291460850, 291470354, 291500970, 291514074, 291533514, 291545178, 291576148, 291586004, 291616272, 291630832, 291644752, 291658832, 291689808, 291700128, 291728712] 30947 291124106 = some 291728712 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_31011 : CheckedPrefix 31011 292323162 :=
  extend_prefix prefix_through_30979 (show checkRows [291741096, 291760808, 291774080, 291805062, 291815382, 291840166, 291855658, 291874378, 291889498, 291914554, 291922810, 291951962, 291966170, 291986830, 292002326, 292027118, 292035758, 292066394, 292080474, 292101138, 292113138, 292143042, 292153374, 292179078, 292193862, 292208838, 292223886, 292254486, 292263702, 292291882, 292302490, 292323162] 30979 291728712 = some 292323162 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_31043 : CheckedPrefix 31043 292936296 :=
  extend_prefix prefix_through_31011 (show checkRows [292338666, 292369678, 292380010, 292404818, 292420322, 292437962, 292452266, 292483284, 292490644, 292521136, 292536646, 292557274, 292570522, 292593562, 292603902, 292631622, 292647134, 292667818, 292679690, 292701290, 292711610, 292742642, 292757838, 292774382, 292789898, 292820138, 292828994, 292860032, 292872320, 292893008, 292906128, 292936296] 31011 292323162 = some 292936296 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_31075 : CheckedPrefix 31075 293533938 :=
  extend_prefix prefix_through_31043 (show checkRows [292945800, 292967064, 292981428, 293001708, 293017228, 293047708, 293055628, 293086678, 293099974, 293118774, 293134300, 293159140, 293169476, 293198132, 293213316, 293229444, 293241860, 293272484, 293282444, 293313506, 293327586, 293343138, 293356410, 293386770, 293397114, 293428182, 293439606, 293460318, 293475838, 293501182, 293511538, 293533938] 31043 292936296 = some 293533938 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_31107 : CheckedPrefix 31107 294139308 :=
  extend_prefix prefix_through_31075 (show checkRows [293548530, 293569230, 293584350, 293615428, 293622340, 293653420, 293668960, 293688064, 293702752, 293727616, 293736976, 293763616, 293778400, 293798560, 293810992, 293842082, 293852442, 293880282, 293893602, 293910162, 293923890, 293952050, 293962130, 293992866, 294005266, 294023026, 294038576, 294068024, 294078392, 294103272, 294118572, 294139308] 31075 293533938 = some 294139308 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_31139 : CheckedPrefix 31139 294750546 :=
  extend_prefix prefix_through_31107 (show checkRows [294151308, 294180012, 294187692, 294218164, 294233716, 294254452, 294269632, 294290800, 294301168, 294330400, 294345958, 294363558, 294375974, 294407094, 294414870, 294445992, 294460992, 294477392, 294492680, 294521960, 294532328, 294559004, 294570284, 294591020, 294606140, 294636920, 294647296, 294670240, 294683488, 294703840, 294719408, 294750546] 31107 294139308 = some 294750546 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_31171 : CheckedPrefix 31171 295353102 :=
  extend_prefix prefix_through_31139 (show checkRows [294758802, 294785442, 294800314, 294818098, 294832690, 294857602, 294867570, 294898716, 294913068, 294933828, 294944388, 294975538, 294984818, 295015970, 295031090, 295046930, 295062506, 295089206, 295099574, 295130732, 295142252, 295159916, 295175496, 295203816, 295212552, 295236312, 295251894, 295272666, 295288218, 295318878, 295327182, 295353102] 31139 294750546 = some 295353102 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_31203 : CheckedPrefix 31203 295960180 :=
  extend_prefix prefix_through_31171 (show checkRows [295368686, 295389466, 295402426, 295425946, 295436314, 295467490, 295479970, 295499626, 295512090, 295543270, 295553662, 295584844, 295600428, 295613388, 295628448, 295657224, 295667080, 295698268, 295710740, 295730900, 295744244, 295775436, 295785828, 295809252, 295823412, 295844208, 295858968, 295885704, 295893384, 295923784, 295939384, 295960180] 31171 295353102 = some 295960180 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_31235 : CheckedPrefix 31235 296565156 :=
  extend_prefix prefix_through_31203 (show checkRows [295975188, 295999836, 296008740, 296037100, 296052188, 296072588, 296085068, 296114416, 296124208, 296148904, 296164510, 296181150, 296196750, 296224830, 296234070, 296265288, 296275944, 296296752, 296312064, 296343286, 296353686, 296378646, 296393046, 296410878, 296425998, 296452558, 296460862, 296492092, 296507452, 296527500, 296540172, 296565156] 31203 295960180 = some 296565156 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_31267 : CheckedPrefix 31267 297177032 :=
  extend_prefix prefix_through_31235 (show checkRows [296574948, 296606184, 296621802, 296640810, 296652010, 296678782, 296688862, 296719750, 296735014, 296751670, 296766358, 296797604, 296806244, 296837492, 296849992, 296868912, 296883312, 296914564, 296924980, 296944852, 296960476, 296980276, 296995904, 297027162, 297035482, 297065974, 297077734, 297097318, 297112934, 297135398, 297145766, 297177032] 31235 296565156 = some 297177032 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_31299 : CheckedPrefix 31299 297779646 :=
  extend_prefix prefix_through_31267 (show checkRows [297192664, 297210520, 297222584, 297253854, 297264270, 297292690, 297307486, 297324046, 297337438, 297368714, 297378314, 297408554, 297419818, 297440670, 297456310, 297482230, 297491590, 297516614, 297532256, 297553112, 297568752, 297599508, 297606612, 297634164, 297649808, 297669248, 297684894, 297707614, 297717982, 297743134, 297758782, 297779646] 31267 297177032 = some 297779646 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_31331 : CheckedPrefix 31331 298393412 :=
  extend_prefix prefix_through_31299 (show checkRows [297792126, 297823038, 297832974, 297862894, 297874990, 297891678, 297905898, 297937204, 297947636, 297978576, 297990576, 298008216, 298022904, 298053864, 298063656, 298088704, 298104360, 298121640, 298135056, 298166374, 298174438, 298205758, 298221418, 298241802, 298257002, 298278362, 298288306, 298319632, 298333712, 298354244, 298365764, 298393412] 31299 297779646 = some 298393412 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_31363 : CheckedPrefix 31363 299007122 :=
  extend_prefix prefix_through_31331 (show checkRows [298402340, 298433672, 298449338, 298466042, 298481706, 298513042, 298523482, 298547242, 298559770, 298579930, 298595600, 298624520, 298634952, 298660024, 298673452, 298693864, 298708584, 298736920, 298744120, 298775072, 298790744, 298808648, 298824008, 298849088, 298858592, 298889948, 298905626, 298926530, 298937282, 298965782, 298976234, 299007122] 31331 298393412 = some 299007122 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_31395 : CheckedPrefix 31395 299608210 :=
  extend_prefix prefix_through_31363 (show checkRows [299022802, 299038162, 299053844, 299080724, 299091172, 299118388, 299130932, 299151844, 299165044, 299196052, 299204908, 299229908, 299244884, 299265800, 299280920, 299312298, 299320650, 299347542, 299360982, 299379942, 299395630, 299420734, 299431194, 299462580, 299475108, 299496032, 299508128, 299539518, 299549886, 299581278, 299595538, 299608210] 31363 299007122 = some 299608210 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_31427 : CheckedPrefix 31427 300225342 :=
  extend_prefix prefix_through_31395 (show checkRows [299623482, 299654878, 299665342, 299694878, 299707358, 299728274, 299741726, 299772086, 299782550, 299805350, 299820630, 299839782, 299854182, 299881062, 299889414, 299920414, 299936118, 299956422, 299971878, 299996358, 300004038, 300035014, 300050018, 300070958, 300083518, 300112510, 300122982, 300149514, 300165194, 300181914, 300196782, 300225342] 31395 299608210 = some 300225342 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_31459 : CheckedPrefix 31459 300839296 :=
  extend_prefix prefix_through_31427 (show checkRows [300235710, 300266494, 300277246, 300298198, 300313910, 300342806, 300352166, 300377310, 300392430, 300410358, 300424638, 300455718, 300464038, 300494090, 300509534, 300529958, 300543422, 300567182, 300577658, 300605498, 300621218, 300640258, 300651778, 300678730, 300689210, 300720150, 300735876, 300752580, 300768292, 300799288, 300808192, 300839296] 31427 300225342 = some 300839296 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_31491 : CheckedPrefix 31491 301447052 :=
  extend_prefix prefix_through_31459 (show checkRows [300849856, 300870828, 300886558, 300917518, 300927022, 300947182, 300962914, 300982626, 300998358, 301029826, 301038210, 301066810, 301080250, 301099546, 301115282, 301140442, 301150522, 301181998, 301197736, 301215712, 301228288, 301259768, 301269128, 301298936, 301313720, 301330504, 301342888, 301372192, 301382432, 301413920, 301426064, 301447052] 31459 300839296 = some 301447052 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_31523 : CheckedPrefix 31523 302065930 :=
  extend_prefix prefix_through_31491 (show checkRows [301462796, 301487276, 301497356, 301522548, 301537668, 301558664, 301574412, 301603476, 301610676, 301640052, 301654956, 301675956, 301690196, 301715396, 301725604, 301752568, 301768320, 301789272, 301801240, 301832750, 301842350, 301873862, 301887362, 301902562, 301918318, 301949834, 301959626, 301990370, 302002914, 302019762, 302035522, 302065930] 31491 301447052 = some 302065930 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_31555 : CheckedPrefix 31555 302676366 :=
  extend_prefix prefix_through_31523 (show checkRows [302076010, 302099050, 302113370, 302133530, 302147018, 302177738, 302186138, 302217668, 302233432, 302253496, 302269262, 302289230, 302299598, 302327198, 302341742, 302362766, 302374574, 302406114, 302415114, 302446656, 302462424, 302479224, 302494996, 302526542, 302536062, 302563098, 302575698, 302595090, 302609426, 302640614, 302651126, 302676366] 31523 302065930 = some 302676366 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_31587 : CheckedPrefix 31587 303286026 :=
  extend_prefix prefix_through_31555 (show checkRows [302689302, 302709894, 302725134, 302752134, 302760518, 302791190, 302806562, 302824490, 302839034, 302863626, 302874146, 302905712, 302921488, 302941264, 302950864, 302982064, 302992576, 303024148, 303039934, 303056734, 303072518, 303097430, 303107366, 303137550, 303150174, 303168654, 303184444, 303216026, 303224858, 303250122, 303264970, 303286026] 31555 302676366 = some 303286026 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_31619 : CheckedPrefix 31619 303905042 :=
  extend_prefix prefix_through_31587 (show checkRows [303301418, 303331958, 303339734, 303366806, 303381126, 303402186, 303417982, 303442622, 303453150, 303483066, 303496026, 303517086, 303529566, 303561166, 303571198, 303596158, 303611958, 303626070, 303641872, 303673478, 303683990, 303715094, 303727190, 303747670, 303761206, 303792406, 303801966, 303827254, 303841078, 303862138, 303877946, 303905042] 31587 303286026 = some 303905042 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_31651 : CheckedPrefix 31651 304522064 :=
  extend_prefix prefix_through_31619 (show checkRows [303912722, 303943934, 303959486, 303980150, 303995462, 304017462, 304026462, 304058088, 304073900, 304093340, 304105988, 304136900, 304147428, 304174536, 304190352, 304205904, 304220264, 304250024, 304260568, 304291088, 304301840, 304322432, 304337024, 304368666, 304379178, 304404490, 304420312, 304436632, 304451416, 304483064, 304491464, 304522064] 31619 303905042 = some 304522064 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_31683 : CheckedPrefix 31683 305133124 :=
  extend_prefix prefix_through_31651 (show checkRows [304537424, 304558520, 304570616, 304593944, 304604488, 304636144, 304650524, 304671164, 304683820, 304710952, 304721500, 304753162, 304768986, 304785866, 304801406, 304833072, 304841136, 304869916, 304882580, 304901588, 304916852, 304946840, 304957396, 304978996, 304994832, 305015948, 305031404, 305062604, 305070284, 305099516, 305112476, 305133124] 31651 304522064 = some 305133124 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_31715 : CheckedPrefix 31715 305751380 :=
  extend_prefix prefix_through_31683 (show checkRows [305148788, 305174132, 305184692, 305216378, 305231226, 305249298, 305261970, 305289690, 305299626, 305330506, 305344234, 305361130, 305374666, 305405242, 305415790, 305447488, 305460128, 305481260, 305495560, 305522692, 305533252, 305557060, 305572640, 305592080, 305607932, 305638748, 305645948, 305675972, 305691812, 305710412, 305726012, 305751380] 31683 305133124 = some 305751380 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_31747 : CheckedPrefix 31747 306369138 :=
  extend_prefix prefix_through_31715 (show checkRows [305761940, 305787812, 305803670, 305824406, 305835926, 305867646, 305877566, 305909288, 305921528, 305938088, 305953376, 305985102, 305995662, 306027390, 306039342, 306057462, 306073326, 306102606, 306112686, 306135726, 306151590, 306172310, 306185906, 306215762, 306223858, 306255598, 306271142, 306292298, 306307658, 306329402, 306338042, 306369138] 31715 305751380 = some 306369138 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_31779 : CheckedPrefix 31779 306985116 :=
  extend_prefix prefix_through_31747 (show checkRows [306385010, 306405026, 306417626, 306449376, 306458448, 306489808, 306505684, 306521812, 306536724, 306565584, 306575880, 306600936, 306613608, 306634776, 306650656, 306681016, 306691600, 306717008, 306730616, 306751792, 306765472, 306797240, 306805688, 306837458, 306851810, 306868706, 306884592, 306908592, 306919152, 306950148, 306966036, 306985116] 31747 306369138 = some 306985116 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_31811 : CheckedPrefix 31811 307606538 :=
  extend_prefix prefix_through_31779 (show checkRows [306995964, 307027164, 307037756, 307068644, 307083876, 307099428, 307114608, 307140312, 307150896, 307182220, 307193100, 307214292, 307230180, 307261972, 307271044, 307296476, 307312372, 307333564, 307348228, 307380026, 307388346, 307412706, 307428606, 307449806, 307465706, 307491146, 307500866, 307530786, 307544226, 307564466, 307577186, 307606538] 31779 306985116 = some 307606538 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_31843 : CheckedPrefix 31843 308224846 :=
  extend_prefix prefix_through_31811 (show checkRows [307616138, 307646826, 307662732, 307677132, 307692492, 307724308, 307734912, 307766008, 307778104, 307799316, 307812948, 307841768, 307850984, 307874744, 307890656, 307911668, 307927220, 307954496, 307962976, 307994440, 308009576, 308030636, 308045096, 308070560, 308079632, 308107712, 308123630, 308144854, 308157526, 308187478, 308197558, 308224846] 31811 307606538 = some 308224846 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_31875 : CheckedPrefix 31875 308839228 :=
  extend_prefix prefix_through_31843 (show checkRows [308239894, 308255254, 308271176, 308303022, 308313630, 308345478, 308355558, 308376786, 308392710, 308423910, 308434526, 308458814, 308473214, 308490494, 308505470, 308537328, 308545680, 308577180, 308592844, 308610988, 308624620, 308650108, 308660412, 308689372, 308704732, 308725972, 308738716, 308764924, 308775420, 308807292, 308823228, 308839228] 31843 308224846 = some 308839228 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_31907 : CheckedPrefix 31907 309466998 :=
  extend_prefix prefix_through_31875 (show checkRows [308853916, 308885416, 308893336, 308924696, 308937432, 308958684, 308973768, 309005650, 309016274, 309038114, 309053802, 309075042, 309090978, 309117618, 309126114, 309158004, 309170676, 309191936, 309207416, 309232928, 309243536, 309275076, 309290596, 309308236, 309319436, 309347948, 309357740, 309389060, 309404996, 309421988, 309435092, 309466998] 31875 308839228 = some 309466998 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_31939 : CheckedPrefix 31939 310089208 :=
  extend_prefix prefix_through_31907 (show checkRows [309477630, 309507646, 309520406, 309539726, 309555678, 309582174, 309592758, 309616278, 309631878, 309653154, 309669112, 309700432, 309707344, 309738896, 309753396, 309774672, 309789896, 309815416, 309825400, 309852760, 309867448, 309887944, 309900184, 309931216, 309941848, 309970868, 309984548, 310001572, 310017508, 310049044, 310059688, 310089208] 31907 309466998 = some 310089208 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_31971 : CheckedPrefix 31971 310702180 :=
  extend_prefix prefix_through_31939 (show checkRows [310101976, 310118824, 310134794, 310164842, 310174522, 310200074, 310216046, 310236374, 310249982, 310281146, 310289546, 310321050, 310337018, 310358318, 310373054, 310392734, 310403382, 310435338, 310449954, 310470546, 310482322, 310513222, 310522342, 310554304, 310569904, 310586944, 310601464, 310630960, 310641328, 310668724, 310680868, 310702180] 31939 310089208 = some 310702180 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_32003 : CheckedPrefix 32003 311334518 :=
  extend_prefix prefix_through_31971 (show checkRows [310718164, 310750136, 310760648, 310786208, 310799888, 310817168, 310832828, 310864412, 310872092, 310904072, 310920062, 310938326, 310954310, 310979894, 310990550, 311021406, 311035926, 311057250, 311068194, 311100184, 311110264, 311138248, 311153288, 311170136, 311185256, 311212640, 311223304, 311252384, 311265184, 311286516, 311302516, 311334518] 31971 310702180 = some 311334518 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_32035 : CheckedPrefix 32035 311952122 :=
  extend_prefix prefix_through_32003 (show checkRows [311343590, 311368358, 311383118, 311403910, 311419910, 311451918, 311459598, 311485326, 311500926, 311522262, 311538268, 311562460, 311572316, 311603916, 311617632, 311637312, 311650112, 311678112, 311688768, 311719728, 311735736, 311750136, 311765844, 311797870, 311807854, 311839882, 311852690, 311874038, 311885558, 311917178, 311927258, 311952122] 32003 311334518 = some 311952122 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_32067 : CheckedPrefix 32067 312570206 :=
  extend_prefix prefix_through_32035 (show checkRows [311968138, 311989018, 312004762, 312030898, 312039346, 312071208, 312086760, 312106160, 312122180, 312143684, 312152756, 312184292, 312200308, 312221656, 312234456, 312266506, 312277186, 312303106, 312316906, 312333994, 312350018, 312382074, 312391866, 312423924, 312434868, 312456240, 312470320, 312502382, 312513006, 312535886, 312551918, 312570206] 32035 311952122 = some 312570206 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_32099 : CheckedPrefix 32099 313202546 :=
  extend_prefix prefix_through_32067 (show checkRows [312586238, 312618306, 312626850, 312656442, 312671562, 312692942, 312706046, 312731686, 312741406, 312773482, 312789106, 312808690, 312821490, 312848982, 312859674, 312891756, 312906540, 312922380, 312938100, 312967260, 312976380, 313008468, 313021300, 313041532, 313057212, 313088760, 313099452, 313121292, 313136140, 313155868, 313170448, 313202546] 32067 312570206 = some 313202546 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_32131 : CheckedPrefix 32131 313825006 :=
  extend_prefix prefix_through_32099 (show checkRows [313211026, 313242398, 313256150, 313276310, 313292358, 313318038, 313328738, 313360418, 313375730, 313392290, 313403522, 313435274, 313445930, 313476138, 313492194, 313509314, 313522274, 313554390, 313564790, 313596908, 313608428, 313629092, 313645152, 313670496, 313681200, 313706800, 313722862, 313744278, 313760278, 313790374, 313797286, 313825006] 32099 313202546 = some 313825006 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_32163 : CheckedPrefix 32163 314449684 :=
  extend_prefix prefix_through_32131 (show checkRows [313840462, 313861882, 313877948, 313903652, 313913444, 313940984, 313957052, 313978472, 313991320, 314023460, 314033180, 314065322, 314078762, 314095898, 314111970, 314140770, 314150706, 314180370, 314193210, 314211570, 314227642, 314255722, 314265930, 314290986, 314307062, 314328446, 314342222, 314374380, 314382828, 314413852, 314428684, 314449684] 32131 313825006 = some 314449684 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_32195 : CheckedPrefix 32195 315077636 :=
  extend_prefix prefix_through_32163 (show checkRows [314463124, 314485156, 314495872, 314526328, 314542408, 314563852, 314576716, 314608228, 314617396, 314649568, 314665654, 314680054, 314696134, 314726890, 314737210, 314764786, 314777650, 314797810, 314813900, 314846082, 314856738, 314881698, 314893578, 314915034, 314929866, 314962054, 314970118, 315002308, 315018372, 315036516, 315052612, 315077636] 32163 314449684 = some 315077636 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_32227 : CheckedPrefix 32227 315701886 :=
  extend_prefix prefix_through_32195 (show checkRows [315088364, 315117624, 315132760, 315154224, 315164784, 315194496, 315205224, 315237426, 315253170, 315269298, 315285400, 315312112, 315321712, 315352852, 315365732, 315387188, 315403292, 315435504, 315443856, 315468048, 315484152, 315505628, 315521468, 315549468, 315558012, 315585624, 315601734, 315622238, 315637214, 315662974, 315673374, 315701886] 32195 315077636 = some 315701886 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_32259 : CheckedPrefix 32259 316330224 :=
  extend_prefix prefix_through_32227 (show checkRows [315715686, 315737166, 315748846, 315780718, 315790702, 315822934, 315838754, 315853442, 315869558, 315901794, 315912486, 315944310, 315955830, 315975350, 315988874, 316019402, 316030146, 316055938, 316071338, 316092830, 316108286, 316134206, 316142606, 316174856, 316189496, 316209320, 316225446, 316251246, 316260462, 316292718, 316308720, 316330224] 32227 315701886 = some 316330224 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_32291 : CheckedPrefix 32291 316957110 :=
  extend_prefix prefix_through_32259 (show checkRows [316343120, 316375380, 316385532, 316410612, 316426164, 316443300, 316457124, 316488564, 316499316, 316529676, 316540716, 316561476, 316577604, 316609272, 316618992, 316644792, 316660928, 316678400, 316694538, 316724178, 316732754, 316763318, 316779458, 316799618, 316813442, 316836882, 316847642, 316879458, 316895586, 316916562, 316929474, 316957110] 32259 316330224 = some 316957110 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_32323 : CheckedPrefix 32323 317590244 :=
  extend_prefix prefix_through_32291 (show checkRows [316966614, 316998114, 317013954, 317031170, 317045810, 317078106, 317087322, 317119620, 317131140, 317151876, 317167476, 317199778, 317210530, 317230690, 317246258, 317265618, 317281298, 317313606, 317322198, 317354022, 317367846, 317389386, 317405286, 317429926, 317440694, 317471094, 317484534, 317502030, 317514830, 317547150, 317557922, 317590244] 32291 316957110 = some 317590244 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_32355 : CheckedPrefix 32355 318210278 :=
  extend_prefix prefix_through_32323 (show checkRows [317606404, 317623604, 317637452, 317669778, 317680530, 317709910, 317722390, 317742262, 317758038, 317784678, 317794790, 317819654, 317835110, 317856662, 317870918, 317902742, 317909462, 317941802, 317957714, 317979274, 317994154, 318020026, 318030790, 318058510, 318074682, 318095642, 318108562, 318136082, 318146834, 318179186, 318193046, 318210278] 32323 317590244 = some 318210278 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_32387 : CheckedPrefix 32387 318849196 :=
  extend_prefix prefix_through_32355 (show checkRows [318226454, 318254534, 318265318, 318297676, 318310604, 318328028, 318342728, 318375090, 318385170, 318411058, 318427240, 318448816, 318461872, 318494240, 318502112, 318534482, 318550666, 318570106, 318586292, 318607892, 318617972, 318650348, 318666536, 318687536, 318700480, 318732860, 318742076, 318770780, 318784860, 318800988, 318817180, 318849196] 32355 318210278 = some 318849196 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_32419 : CheckedPrefix 32419 319478474 :=
  extend_prefix prefix_through_32387 (show checkRows [318859988, 318887708, 318900188, 318921068, 318937260, 318968508, 318979304, 319000904, 319013576, 319035172, 319051108, 319083148, 319091788, 319124188, 319139420, 319157924, 319174124, 319200044, 319209844, 319240820, 319257020, 319276892, 319287980, 319320390, 319330758, 319363170, 319378506, 319395786, 319411978, 319437178, 319447978, 319478474] 32387 318849196 = some 319478474 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_32451 : CheckedPrefix 32451 320107480 :=
  extend_prefix prefix_through_32419 (show checkRows [319491434, 319512634, 319526746, 319559168, 319568384, 319594304, 319609964, 319631564, 319646084, 319678512, 319686608, 319713488, 319729696, 319750144, 319766360, 319790264, 319800248, 319832324, 319846184, 319865824, 319878784, 319911224, 319922036, 319954478, 319970698, 319985386, 320001608, 320033528, 320043512, 320075048, 320086648, 320107480] 32419 319478474 = some 320107480 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_32483 : CheckedPrefix 32483 320742414 :=
  extend_prefix prefix_through_32451 (show checkRows [320120440, 320149304, 320160104, 320186064, 320202288, 320223168, 320239396, 320267212, 320275852, 320302972, 320319202, 320340838, 320357062, 320382262, 320391526, 320423992, 320440224, 320461440, 320473600, 320504344, 320513944, 320541772, 320556748, 320574028, 320589516, 320621256, 320632080, 320664558, 320675310, 320696910, 320712894, 320742414] 32451 320107480 = some 320742414 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_32515 : CheckedPrefix 32515 321368468 :=
  extend_prefix prefix_through_32483 (show checkRows [320753238, 320778582, 320794350, 320810478, 320826078, 320857902, 320866110, 320898600, 320914844, 320936504, 320949104, 320974448, 320985264, 321017760, 321034008, 321054600, 321066600, 321094452, 321105284, 321137786, 321153018, 321168698, 321184950, 321217456, 321226528, 321255760, 321268760, 321290432, 321306560, 321335360, 321346196, 321368468] 32483 320742414 = some 321368468 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_32547 : CheckedPrefix 32547 321999528 :=
  extend_prefix prefix_through_32515 (show checkRows [321383228, 321404900, 321420860, 321452300, 321460940, 321491532, 321504732, 321525756, 321541580, 321567580, 321577516, 321607076, 321622340, 321640916, 321653924, 321686454, 321697294, 321729826, 321746092, 321763372, 321777148, 321809684, 321818644, 321848668, 321861676, 321883368, 321899280, 321927168, 321937920, 321962736, 321979008, 321999528] 32515 321368468 = some 321999528 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_32579 : CheckedPrefix 32579 322641500 :=
  extend_prefix prefix_through_32547 (show checkRows [322015440, 322044920, 322052120, 322083872, 322098848, 322120544, 322136384, 322160832, 322171680, 322199580, 322215564, 322237268, 322248788, 322281348, 322292040, 322324602, 322338546, 322354482, 322369890, 322401306, 322411514, 322444082, 322457106, 322473666, 322488962, 322521534, 322532094, 322558134, 322574390, 322596106, 322608922, 322641500] 32547 321999528 = some 322641500 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_32611 : CheckedPrefix 32611 323277862 :=
  extend_prefix prefix_through_32579 (show checkRows [322650140, 322681640, 322696440, 322718160, 322734448, 322755616, 322766476, 322799062, 322815354, 322835514, 322848546, 322877058, 322886274, 322915894, 322931770, 322948410, 322964090, 322995770, 323006630, 323034566, 323047526, 323069258, 323085558, 323118160, 323126800, 323152880, 323165936, 323187668, 323203956, 323236564, 323245252, 323277862] 32579 322641500 = some 323277862 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_32643 : CheckedPrefix 32643 323901604 :=
  extend_prefix prefix_through_32611 (show checkRows [323293582, 323312206, 323327782, 323351462, 323362262, 323392214, 323408130, 323429450, 323440586, 323473206, 323484078, 323512878, 323529182, 323545982, 323560802, 323587946, 323598818, 323630894, 323642894, 323664206, 323680518, 323713150, 323722222, 323747662, 323763502, 323781982, 323798300, 323830556, 323838748, 323866720, 323882164, 323901604] 32611 323277862 = some 323901604 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_32675 : CheckedPrefix 32675 324541522 :=
  extend_prefix prefix_through_32643 (show checkRows [323917924, 323944036, 323954916, 323987562, 324000042, 324021806, 324034846, 324067078, 324077950, 324110602, 324126338, 324141218, 324156194, 324186658, 324197542, 324227222, 324239542, 324260062, 324274054, 324306262, 324317142, 324342534, 324358866, 324380642, 324396974, 324422750, 324430670, 324462422, 324478742, 324500522, 324515402, 324541522] 32643 323901604 = some 324541522 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_32707 : CheckedPrefix 32707 325178536 :=
  extend_prefix prefix_through_32675 (show checkRows [324550834, 324582674, 324599012, 324620792, 324632888, 324662588, 324672620, 324698492, 324714832, 324732256, 324748264, 324780950, 324791798, 324824054, 324835238, 324855718, 324870558, 324903250, 324914146, 324938242, 324954082, 324972658, 324989006, 325019966, 325028606, 325060638, 325076710, 325096510, 325110334, 325135534, 325145830, 325178536] 32675 324541522 = some 325178536 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_32739 : CheckedPrefix 32739 325811896 :=
  extend_prefix prefix_through_32707 (show checkRows [325192360, 325214164, 325227244, 325255276, 325265580, 325298292, 325313152, 325330576, 325346932, 325379648, 325388288, 325421006, 325434062, 325454174, 325470534, 325502454, 325513254, 325532454, 325548816, 325570632, 325586992, 325618276, 325626996, 325659196, 325673140, 325694956, 325710052, 325736236, 325745836, 325776832, 325793200, 325811896] 32707 325178536 = some 325811896 from by decide +kernel)

set_option maxRecDepth 8192 in
private theorem prefix_through_32767 : CheckedPrefix 32767 326371000 :=
  extend_prefix prefix_through_32739 (show checkRows [325824984, 325856568, 325866744, 325899112, 325915480, 325932184, 325946212, 325973572, 325984484, 326017232, 326030232, 326052048, 326067536, 326095604, 326106212, 326132412, 326147892, 326169252, 326184132, 326213572, 326220484, 326253064, 326269444, 326290828, 326307208, 326333416, 326344000, 326371000] 32739 325811896 = some 326371000 from by decide +kernel)


private theorem pi_coefficient_bounds :
    (303963550 / 1000000000 : ℝ) ≤ 3 / Real.pi ^ 2 ∧
      3 / Real.pi ^ 2 ≤ (303963552 / 1000000000 : ℝ) := by
  have hlow := pow_le_pow_left₀ (show (0 : ℝ) ≤ 3.14159265358979323846 by norm_num)
    Real.pi_gt_d20.le 2
  have hhigh := pow_le_pow_left₀ Real.pi_pos.le Real.pi_lt_d20.le 2
  constructor
  · apply (le_div_iff₀ (pow_pos Real.pi_pos 2)).2
    linarith only [hhigh]
  · apply (div_le_iff₀ (pow_pos Real.pi_pos 2)).2
    linarith only [hlow]

theorem half_totient_error_prefix (x : ℝ) (h3 : 3 ≤ x) (hx : x < 32768) :
    |(∑ n ∈ Finset.Icc 1 (Nat.floor x), (Nat.totient n : ℝ)) -
        (3 / Real.pi ^ 2) * x ^ 2| ≤ (91 / 200 : ℝ) * x * Real.log x := by
  let n := Nat.floor x
  let A := 3 / Real.pi ^ 2
  have hx0 : 0 ≤ x := by linarith
  have hnlo : 3 ≤ n := (Nat.le_floor_iff hx0).mpr (by simpa using h3)
  have hnhi : n ≤ 32767 := by
    have hlt : n < 32768 := by
      exact_mod_cast (Nat.floor_le hx0).trans_lt hx
    omega
  have hnx : (n : ℝ) ≤ x := Nat.floor_le hx0
  have hxn : x ≤ (n : ℝ) + 1 := (Nat.lt_floor_add_one x).le
  have hcast : (∑ m ∈ Finset.Icc 1 n, (Nat.totient m : ℝ)) = ↑(prefixTotient n) := by
    simp [prefixTotient]
  change |(∑ m ∈ Finset.Icc 1 n, (Nat.totient m : ℝ)) - A * x ^ 2| ≤ _
  rw [hcast]
  have hA : 0 ≤ A := by positivity
  have hlo := mul_le_mul_of_nonneg_right pi_coefficient_bounds.1 (sq_nonneg (n : ℝ))
  have hhi := mul_le_mul_of_nonneg_right pi_coefficient_bounds.2 (sq_nonneg ((n : ℝ) + 1))
  have hnx2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg n) hnx 2) hA
  have hxn2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx0 hxn 2) hA
  dsimp only [A] at hnx2 hxn2 ⊢
  by_cases hcase : n = 3
  · have hS : prefixTotient n = 4 := by rw [hcase]; decide
    rw [hcase] at hlo hhi hnx2 hxn2
    rw [hS]
    have hlog : Real.log 3 ≤ Real.log x := Real.log_le_log (by norm_num) h3
    have hM := mul_le_mul h3 hlog (Real.log_nonneg (by norm_num)) hx0
    apply abs_le.mpr
    constructor <;> linarith only [hlo, hhi, hnx2, hxn2, hM, Real.log_three_gt_d9]
  · have hrow := prefix_through_32767.rows n (by omega) hnhi
    unfold Row at hrow
    let k := Nat.log2 n
    have hloRow : 2 * (prefixTotient n : ℝ) * 1000000000 ≤
        2 * 303963550 * (n : ℝ) ^ 2 + (n : ℝ) * (k : ℝ) * 630763933 := by
      exact_mod_cast hrow.1
    have hhiRow : 2 * 303963552 * ((n : ℝ) + 1) ^ 2 ≤
        2 * (prefixTotient n : ℝ) * 1000000000 + (n : ℝ) * (k : ℝ) * 630763933 := by
      exact_mod_cast hrow.2
    have hpow : 2 ^ k ≤ n := by
      dsimp only [k]
      rw [Nat.log2_eq_log_two]
      exact Nat.pow_log_le_self 2 (by omega : n ≠ 0)
    have hpowR : ((2 : ℝ) ^ k) ≤ x := (by exact_mod_cast hpow : (2 : ℝ) ^ k ≤ n).trans hnx
    have hlog := Real.log_le_log (by positivity) hpowR
    rw [Real.log_pow] at hlog
    have hlog' : (k : ℝ) * (630763933 / 1000000000 : ℝ) ≤ (91/100 : ℝ) * Real.log x := by
      calc
        _ ≤ (k : ℝ) * ((91/100 : ℝ) * Real.log 2) :=
          mul_le_mul_of_nonneg_left (by linarith only [Real.log_two_gt_d9]) (Nat.cast_nonneg k)
        _ = (91/100 : ℝ) * ((k : ℝ) * Real.log 2) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hlog (by norm_num)
    have hbound := mul_le_mul hnx hlog' (by positivity) hx0
    apply abs_le.mpr
    constructor <;> linarith only [hlo, hhi, hnx2, hxn2, hloRow, hhiRow, hbound]

#print axioms half_totient_error_prefix

end CrowdSharpTotient

namespace SharpBounds

/-- Airtight Mathlib-bound spec: for all real `x ≥ 3`,
    `|∑_{n ≤ x} φ(n) - (3 / π²) * x²| ≤ C * x * log x` (`C = 1/2`). -/
def TmeTotientSumErrorBound (C : ℝ) : Prop :=
  ∀ x : ℝ, 3 ≤ x →
    |(∑ n ∈ Finset.Icc 1 (Nat.floor x), (Nat.totient n : ℝ)) - (3 / Real.pi ^ 2) * x ^ 2| ≤
      C * x * Real.log x


theorem target_bound : TmeTotientSumErrorBound (91 / 200) := by
  intro x hx
  by_cases h : x < 32768
  · exact CrowdSharpTotient.half_totient_error_prefix x hx h
  · exact CrowdSharpTotient.half_totient_error_tail x (le_of_not_gt h)

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
