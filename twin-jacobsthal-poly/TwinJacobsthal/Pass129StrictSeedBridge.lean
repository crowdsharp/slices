import TwinJacobsthal.Pass129SelbergLevel
import TwinJacobsthal.Pass111Level
import TwinJacobsthal.Pass128PrimeChain

/-! Exact strict divisor cutoff and a bridge from inclusive normalized J to the
actual finite Selberg upper seed. Endpoint slack remains explicit. -/
namespace TwinJacobsthal.Pass129
open scoped BigOperators
open Goldbach.LogDP Goldbach.ArithmeticSupports
noncomputable section
set_option maxHeartbeats 3000000

theorem strict_primes_eq_rough (z : ℝ) : strictSievePrimes z = roughPrimes ⌈z⌉₊ := by
  ext p
  simp only [mem_strictSievePrimes,mem_roughPrimes,Nat.lt_ceil]
  tauto

theorem strict_primes_nat (q : ℕ) : strictSievePrimes (q : ℝ) = roughPrimes q := by
  simpa using strict_primes_eq_rough (q : ℝ)

theorem G2_cast_strict_cutoff (Q : Finset ℕ) {x : ℝ} (hx : 0 < x) :
    (selbergG2 Q x : ℝ) = supportSum Q jWeight ((⌈x⌉₊-1 : ℕ) : ℝ) := by
  have hc : 0 < ⌈x⌉₊ := Nat.ceil_pos.mpr hx
  unfold selbergG2 selbergMass selbergDivisorFamily supportSum
  simp only [Rat.cast_sum,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro d hd
  have hcut : ((∏ p ∈ d, p : ℕ) : ℝ) < x ↔
      (∏ p ∈ d, (p : ℝ)) ≤ ((⌈x⌉₊-1 : ℕ) : ℝ) := by
    rw [← Nat.cast_prod, ← Nat.lt_ceil, Nat.cast_le]
    omega
  simp only [hcut]
  split_ifs <;> simp [selbergPrimeMass,jWeight]

theorem supportSum_le_strict_G2 {Q : Finset ℕ} (hQ : ∀ p ∈ Q, 5 ≤ p)
    {W x : ℝ} (hWx : W < x) : supportSum Q jWeight W ≤ (selbergG2 Q x : ℝ) := by
  unfold supportSum selbergG2 selbergMass selbergDivisorFamily
  simp only [Rat.cast_sum,Finset.sum_filter]
  apply Finset.sum_le_sum
  intro d hd
  have hm : (selbergPrimeMass d : ℝ) = ∏ p ∈ d, jWeight p := by
    simp [selbergPrimeMass,jWeight]
  have hnon : 0 ≤ ∏ p ∈ d, jWeight p := Finset.prod_nonneg (fun p hp =>
    jWeight_nonneg (by have := hQ p (Finset.mem_powerset.mp hd hp); omega))
  simp only [Nat.cast_prod]
  split_ifs <;> simp only [hm,Rat.cast_zero] <;> linarith

theorem strict_seed_normalized_le {q : ℕ} {W x : ℝ} (hx : 1 < x) (hWx : W < x)
    (hJ : 0 < normalizedJ (roughPrimes q) W) :
    (1 / (selbergG2 (strictSievePrimes (q : ℝ)) x : ℝ)) / sieveV q ≤
      1 / normalizedJ (roughPrimes q) W := by
  rw [strict_primes_nat]
  have hQ : ∀ p ∈ roughPrimes q, 5 ≤ p := fun p hp => (mem_roughPrimes.mp hp).2.1
  have hg : (0 : ℝ) < selbergG2 (roughPrimes q) x := by exact_mod_cast selbergG2_pos hQ hx
  have hs := supportSum_le_strict_G2 hQ hWx
  have hj : normalizedJ (roughPrimes q) W ≤ sieveV q * (selbergG2 (roughPrimes q) x : ℝ) := by
    rw [← Pass101.density_eq_V]
    exact mul_le_mul_of_nonneg_left hs (Goldbach.LogDP.sieveDensity_pos
      (fun p hp => by have := hQ p hp; omega)).le
  have inv := one_div_le_one_div_of_le hJ hj
  convert inv using 1 <;> ring

theorem strict_seed_from_arithmetic {q : ℕ} {u x e : ℝ} (hq : 1 < (q : ℝ))
    (hu : 0 ≤ u) (hcut : (q : ℝ)^u < x) (he : e < 1)
    (htail : 1 - Pass107.arithmetic q u ≤ e) :
    (1 / (selbergG2 (strictSievePrimes (q : ℝ)) x : ℝ)) / sieveV q ≤ 1 / (1-e) := by
  have hpow : 1 ≤ (q : ℝ)^u := Real.one_le_rpow hq.le hu
  have hJ : 0 < Pass107.arithmetic q u := by linarith
  dsimp only [Pass107.arithmetic] at htail hJ
  exact (strict_seed_normalized_le (by linarith) hcut hJ).trans
    (one_div_le_one_div_of_le (by linarith : 0 < 1-e) (by linarith))

end
end TwinJacobsthal.Pass129
