import TwinJacobsthal.SieveProductFactorization
import Mathlib.NumberTheory.EulerProduct.Basic
import Mathlib.NumberTheory.Harmonic.Bounds

open scoped BigOperators
namespace TwinJacobsthal
noncomputable section

/-- All positive integers below N occur in the finite-prime Euler product.
No asymptotic prime distribution estimate is used. -/
theorem harmonic_le_mertensPartialProduct_inv (N : ℕ) :
    (harmonic (N - 1) : ℝ) ≤ (mertensPartialProduct N)⁻¹ := by
  let f : ℕ →* ℝ := {
    toFun := fun n => (n : ℝ)⁻¹
    map_one' := by simp
    map_mul' := by intro a b; simp [mul_inv, mul_comm] }
  have hf : ∀ {p : ℕ}, p.Prime → ‖f p‖ < 1 := by
    intro p hp
    have h : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
    change ‖(p : ℝ)⁻¹‖ < 1
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact inv_lt_one_of_one_lt₀ h
  have hs := (EulerProduct.summable_and_hasSum_smoothNumbers_prod_primesBelow_geometric hf N).2
  have hi := hasSum_subtype_iff_indicator.mp hs
  have he : (∏ p ∈ N.primesBelow, (1 - f p)⁻¹) = (mertensPartialProduct N)⁻¹ := by
    rw [Nat.primesBelow, Finset.prod_filter, mertensPartialProduct, ← Finset.prod_inv_distrib]
    apply Finset.prod_congr rfl
    intro p hp
    by_cases h : p.Prime <;> simp [h, mertensFactorNat, f, one_div]
  rw [he] at hi
  have hb := sum_le_hasSum (Finset.Icc 1 (N - 1)) (fun n _ => by
    exact Set.indicator_nonneg (fun _ _ => inv_nonneg.mpr (Nat.cast_nonneg _)) _) hi
  rw [harmonic_eq_sum_Icc, Rat.cast_sum] 
  convert hb using 1
  apply Finset.sum_congr rfl
  intro n hn
  have h := Finset.mem_Icc.mp hn
  have hn0 : 0 < n := by omega
  have hnN : n < N := by omega
  rw [Set.indicator_of_mem (Nat.mem_smoothNumbers_of_lt hn0 hnN)]
  simp [f]

theorem log_le_mertensPartialProduct_inv {N : ℕ} (hN : 1 ≤ N) :
    Real.log (N : ℝ) ≤ (mertensPartialProduct N)⁻¹ := by
  have hh := log_add_one_le_harmonic (N - 1)
  rw [Nat.sub_add_cancel hN] at hh
  exact hh.trans (harmonic_le_mertensPartialProduct_inv N)

theorem log_le_mertensProduct_inv {z : ℝ} (hz : 1 < z) :
    Real.log z ≤ (mertensProduct z)⁻¹ := by
  have hN : 1 ≤ ⌈z⌉₊ := by
    have : (1 : ℕ) < ⌈z⌉₊ := Nat.lt_ceil.mpr (by simpa using hz)
    omega
  exact (Real.log_le_log (by linarith : 0 < z) (Nat.le_ceil z)).trans
    (log_le_mertensPartialProduct_inv hN)

theorem mertensProduct_log_le_one {z : ℝ} (hz : 1 < z) :
    mertensProduct z * Real.log z ≤ 1 := by
  have hm : 0 < mertensProduct z := mertensPartialProduct_pos ⌈z⌉₊
  have hh := mul_le_mul_of_nonneg_left (log_le_mertensProduct_inv hz) hm.le
  simpa only [mul_inv_cancel₀ hm.ne'] using hh

/-- A finite twin-product enclosure upgrades the elementary Mertens bound. -/
theorem sieveV_log_sq_le_partial {z : ℝ} (hz : 3 < z) (N : ℕ) (hN : N ≤ ⌈z⌉₊) :
    sieveV z * (Real.log z)^2 ≤ 12 * twinPrimePartialProduct N := by
  have hm := mertensProduct_log_le_one (by linarith : 1 < z)
  have hm0 : 0 ≤ mertensProduct z * Real.log z :=
    mul_nonneg (mertensPartialProduct_pos _).le (Real.log_pos (by linarith)).le
  have hsq : (mertensProduct z)^2 * (Real.log z)^2 ≤ 1 := by nlinarith
  have hbound := mul_le_mul_of_nonneg_right (sieveV_partial_upper hz N hN) (sq_nonneg (Real.log z))
  have hc : 0 < 12 * twinPrimePartialProduct N :=
    mul_pos (by norm_num) (twinPrimePartialProduct_pos N)
  nlinarith [mul_le_mul_of_nonneg_left hsq hc.le]

/-- A non-sharp but unconditional logarithmic upper bound for every z>3. -/
theorem sieveV_log_sq_le_nine {z : ℝ} (hz : 3 < z) :
    sieveV z * (Real.log z)^2 ≤ 9 := by
  have hN : 4 ≤ ⌈z⌉₊ := by have : (3 : ℕ) < ⌈z⌉₊ := Nat.lt_ceil.mpr hz; omega
  have h := sieveV_log_sq_le_partial hz 4 hN
  norm_num [twinPrimePartialProduct, twinPrimeFactorNat, twinLocalFactor,
    Finset.prod_range_succ] at h
  exact h

end
end TwinJacobsthal
