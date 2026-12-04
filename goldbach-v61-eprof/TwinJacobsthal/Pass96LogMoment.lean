import Goldbach.NormalizedJ
import Goldbach.J0BandCutoff
import TwinJacobsthal.PrimeLogChebyshev

open scoped BigOperators
open Goldbach Goldbach.ArithmeticSupports Goldbach.LogDP
namespace TwinJacobsthal.Pass96
noncomputable section

/-- First logarithmic moment bound for the mass beyond W, with prime
selection probability exactly 2/p after Euler normalization. -/
theorem normalizedJ_log_tail (P : Finset ℕ) (hP : ∀ p ∈ P, 3 ≤ p)
    (W : ℝ) (hW : 0 < W) :
    (1 - normalizedJ P W) * Real.log W ≤ ∑ p ∈ P, 2 * Real.log p / p := by
  classical
  induction P using Finset.induction_on generalizing W with
  | empty =>
    by_cases hw : 1 ≤ W
    · simp [normalizedJ, LogDP.sieveDensity, supportSum, hw]
    · have hlog := Real.log_nonpos hW.le (le_of_not_ge hw)
      simpa [normalizedJ, LogDP.sieveDensity, supportSum, hw] using hlog
  | @insert p P hp ih =>
    have hp3 := hP p (Finset.mem_insert_self _ _)
    have hP' : ∀ r ∈ P, 3 ≤ r := fun r hr => hP r (Finset.mem_insert_of_mem hr)
    have hpR : (3:ℝ) ≤ p := by exact_mod_cast hp3
    have hp0 : (0:ℝ) < p := by linarith
    have hp1 : (1:ℝ) ≤ p := by linarith
    have hA := ih hP' W hW
    have hB := ih hP' (W/p) (div_pos hW hp0)
    rw [Real.log_div hW.ne' hp0.ne'] at hB
    have hJ := (normalizedJ_bounds hP' (W/p)).1
    have hlog := Real.log_nonneg hp1
    have hC : (1-normalizedJ P (W/p))*Real.log W ≤
        (∑ r ∈ P, 2*Real.log r/r) + Real.log p := by
      nlinarith [mul_nonneg hJ hlog]
    have he : normalizedJ (insert p P) W =
        (1-2/(p:ℝ))*normalizedJ P W + (2/(p:ℝ))*normalizedJ P (W/p) := by
      rw [normalizedJ_insert hp hp3]
      unfold normalizedJ
      ring
    have h1 := mul_le_mul_of_nonneg_left hA (density_factor_pos hp3).le
    have h2 := mul_le_mul_of_nonneg_left hC (div_nonneg (by norm_num : (0:ℝ) ≤ 2) hp0.le)
    rw [he, Finset.sum_insert hp]
    convert add_le_add h1 h2 using 1 <;> ring

/-- Global lower envelope for the normalized denominator at all positive
exponents, uniform for q >= 180000. -/
theorem normalizedJ_rough_log_lower {q : ℕ} {X : ℝ} (hq : 180000 ≤ q) (hX : 0 < X) :
    1 - (67/30)/X ≤ normalizedJ (roughPrimes q) ((q:ℝ)^X) := by
  have hq' : (180000:ℝ) ≤ q := by exact_mod_cast hq
  have hp : ∀ p ∈ roughPrimes q, 3 ≤ p := fun p hp => by
    have := (mem_roughPrimes.mp hp).2.1
    omega
  have hq0 : (0:ℝ) < q := by linarith
  have hm := normalizedJ_log_tail _ hp _ (Real.rpow_pos_of_pos hq0 X)
  rw [Real.log_rpow hq0] at hm
  have hs : roughPrimes q ⊆ (q+1).primesBelow := by
    intro p hp
    have h := mem_roughPrimes.mp hp
    exact Nat.mem_primesBelow.mpr ⟨by omega,h.2.2⟩
  have hl := Finset.sum_le_sum_of_subset_of_nonneg (f:=fun p : ℕ => Real.log (p:ℝ)/(p:ℝ)) hs
    (fun p hp _ => div_nonneg (Real.log_nonneg (by exact_mod_cast (Nat.mem_primesBelow.mp hp).2.one_lt.le))
      (Nat.cast_nonneg _))
  have hsmall := hl.trans (prime_log_div_sum_le_log_add (N:=q) (by omega))
  have he : (∑ p ∈ roughPrimes q, 2*Real.log p/p) =
      2*(∑ p ∈ roughPrimes q, Real.log p/p) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro p _
    ring
  rw [he] at hm
  have h4 : Real.log 4 ≤ (7/5:ℝ) := by
    rw [show (4:ℝ)=2^2 by norm_num,Real.log_pow]
    linarith [Real.log_two_lt_d9]
  have h12 := band_log_ge_twelve_of_180k hq'
  have ha : (1-normalizedJ (roughPrimes q) ((q:ℝ)^X))*X ≤ 67/30 := by
    apply le_of_mul_le_mul_right _ (show 0 < Real.log (q:ℝ) by linarith)
    linarith only [hm,hsmall,h4,h12]
  have hb := (le_div_iff₀ hX).mpr ha
  linarith

end
end TwinJacobsthal.Pass96
