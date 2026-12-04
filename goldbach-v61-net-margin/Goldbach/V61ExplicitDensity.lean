import Goldbach.V61ExplicitBoxWindow
import Goldbach.BuchstabDominance
import TwinJacobsthal.Pass100VGlobal

noncomputable section
namespace Goldbach.ExplicitP2P3
open Goldbach.ArithmeticSupports Goldbach.LogDP Goldbach.SelbergCounting TwinJacobsthal

def cutoffPrimes (N : ℕ) : Finset ℕ := strictSievePrimes (sieveCutoff N)

theorem cutoffPrimes_prime {N p : ℕ} (hp : p ∈ cutoffPrimes N) : p.Prime ∧ 5 ≤ p :=
  let h := (mem_strictSievePrimes (sieveCutoff N) p).mp hp
  ⟨h.1,h.2.1⟩

theorem cutoffPrimes_covered (N : ℕ) {q : ℕ} (hq : q.Prime) (hq5 : 5 ≤ q)
    (hlt : (q : ℝ) < sieveCutoff N) : q ∈ cutoffPrimes N :=
  (mem_strictSievePrimes (sieveCutoff N) q).mpr ⟨hq,hq5,hlt⟩

private theorem exp_lower_for_density :
    (56057/100000 : ℝ) ≤ Real.exp (-(57721607/100000000 + (61/50)/776)) := by
  let x : ℝ := 57721607/100000000 + (61/50)/776
  have h := Real.exp_bound' (x := x) (by norm_num [x]) (by norm_num [x])
    (n := 12) (by decide)
  have hu : Real.exp x ≤ 100000/56057 := h.trans (by norm_num [x, Finset.sum_range_succ, Nat.factorial])
  change (56057/100000 : ℝ) ≤ Real.exp (-x)
  rw [Real.exp_neg, ← one_div]
  convert one_div_le_one_div_of_le (Real.exp_pos x) hu using 1
  norm_num

theorem log_cutoff_at_threshold {M : ℝ} (hM : 10^2300 ≤ M) :
    Real.log (sieveCutoff M) = (5/34 : ℝ) * Real.log M := by
  unfold sieveCutoff
  exact Real.log_rpow ((by positivity : (0 : ℝ)<10^2300).trans_le hM) _

theorem cutoff_ge_at_threshold {M : ℝ} (hM : 10^2300 ≤ M) :
    200000 ≤ sieveCutoff M := by
  have hz : 0 < sieveCutoff M := by
    unfold sieveCutoff
    exact Real.rpow_pos_of_pos ((by positivity : (0 : ℝ)<10^2300).trans_le hM) _
  have hL : 777 ≤ Real.log (sieveCutoff M) := by
    rw [log_cutoff_at_threshold hM]
    linarith only [log_ge_at_threshold hM]
  have ht := Real.sum_le_exp_of_nonneg (x := (777 : ℝ)) (by norm_num) 3
  have hmid : (200000 : ℝ) ≤ Real.exp 777 :=
    (by norm_num [Finset.sum_range_succ, Nat.factorial] :
      (200000 : ℝ) ≤ ∑ i ∈ Finset.range 3, (777 : ℝ)^i / i.factorial).trans ht
  exact hmid.trans ((Real.exp_le_exp.mpr hL).trans_eq (Real.exp_log hz))

/-- An unconditional density estimate from the available checked reciprocal
prime bound, at the actual explicit cutoff. -/
theorem density_lower_11510 {M : ℝ} (hM : 10^2300 ≤ M) :
    115.10 ≤ sieveV (sieveCutoff M) * (Real.log M)^2 := by
  let z := sieveCutoff M
  have hz := cutoff_ge_at_threshold hM
  have hz1 : 1 < z := by change 1 < sieveCutoff M; linarith only [hz]
  have hz3 : 3 < z := by linarith only [hz1, hz]
  have hL : 777 ≤ Real.log z := by
    change 777 ≤ Real.log (sieveCutoff M)
    rw [log_cutoff_at_threshold hM]
    linarith only [log_ge_at_threshold hM]
  have hL' : 776 ≤ Real.log (z-1) := by
    have hlog := Real.log_le_log (by linarith only [hz1] : 0 < z/2)
      (by linarith only [hz] : z/2 ≤ z-1)
    rw [Real.log_div (ne_of_gt (zero_lt_one.trans hz1)) (by norm_num)] at hlog
    linarith only [hlog, hL, Real.log_two_lt_d9]
  have hη := (abs_le.mp (Pass100.reciprocal_error hz)).2.trans
    (div_le_div_of_nonneg_left (by norm_num : (0 : ℝ)≤61/50) (by norm_num) hL')
  have hMertens := Pass100Replay.mertensProduct_log_lower_of_prime_error hz1 hη
  have hM' : (56057/100000 : ℝ) ≤ mertensProduct z * Real.log z :=
    exp_lower_for_density.trans ((Real.exp_le_exp.mpr (by
      linarith only [eulerMascheroniConstant_enclosure_pass34.2])).trans hMertens)
  have hC := twinPrimeConstant_enclosure.1
  have hCs : (0 : ℝ) ≤ twinPrimeConstant := by linarith only [hC]
  have h0 : (12 : ℝ) * (66014673/100000000) * (56057/100000)^2 ≤
      12 * twinPrimeConstant * (mertensProduct z * Real.log z)^2 :=
    mul_le_mul (by linarith only [hC])
      (pow_le_pow_left₀ (by norm_num : (0 : ℝ)≤56057/100000) hM' 2)
      (sq_nonneg _) (by linarith only [hCs])
  have hV : (12 : ℝ) * (66014673/100000000) * (56057/100000)^2 ≤ sieveV z * (Real.log z)^2 := by
    apply h0.trans
    rw [mul_pow, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (sieveV_twin_constant_lower hz3) (sq_nonneg _)
  change (115.10 : ℝ) ≤ sieveV z * (Real.log M)^2
  have hu : Real.log z = (5/34 : ℝ)*Real.log M := log_cutoff_at_threshold hM
  rw [hu, mul_pow, ← mul_assoc] at hV
  have hv := mul_le_mul_of_nonneg_left hV (by norm_num : (0 : ℝ) ≤ (34/5)^2)
  norm_num at hv
  linarith only [hv]

theorem goldbachDensity_lower_11510 {N : ℕ} (hN : (10 : ℝ)^2300 ≤ N) :
    115.10 ≤ goldbachDensity N (cutoffPrimes N) * (Real.log N)^2 := by
  have h := sieveDensity_le_goldbachDensity N (P := cutoffPrimes N) (fun p hp => (cutoffPrimes_prime hp).2)
  have he : Goldbach.LogDP.sieveDensity (cutoffPrimes N) = sieveV (sieveCutoff N) := by
    rw [sieveV_eq_prime_product]
    rfl
  rw [he] at h
  exact (density_lower_11510 hN).trans (mul_le_mul_of_nonneg_right h (sq_nonneg _))

/-- The slightly larger net score needed when using the checked density. -/
theorem sufficient_window_constants_with_11510 {M : ℝ} (hM : 10^2300 ≤ M) :
    0.01118 * M ≤ 0.000584 * 115.10 * ((M-15)/6) ∧
    0.00559 * M ≤ 0.000584 * 115.10 * ((M-26)/12) := by
  have h := (by norm_num : (10 : ℝ)^6 ≤ 10^2300).trans hM
  constructor <;> linarith only [h]

end Goldbach.ExplicitP2P3
