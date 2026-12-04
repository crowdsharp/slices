import TwinJacobsthal.Pass108Tail
import TwinJacobsthal.Pass107Arithmetic
import TwinJacobsthal.Pass100Prime
namespace TwinJacobsthal.Pass108
open Goldbach Goldbach.LogDP Goldbach.ArithmeticSupports Pass107
noncomputable section

def meanTime (q : ℕ) := ∑ p ∈ roughPrimes q, logTime q p*(2/(p:ℝ))

private theorem time_bounds {q : ℕ} (hq : 1<(q:ℝ)) {p : ℕ} (hp : p∈roughPrimes q) :
    0≤logTime q p ∧ logTime q p≤1 := by
  obtain ⟨hlt,hn,_⟩ := mem_roughPrimes.mp hp
  have hpr : (1:ℝ)≤p := by exact_mod_cast (show 1≤p by omega)
  have hr : (p:ℝ)≤q := by exact_mod_cast hlt.le
  exact ⟨div_nonneg (Real.log_nonneg hpr) (Real.log_pos hq).le,
    (div_le_one (Real.log_pos hq)).mpr (Real.log_le_log (by linarith) hr)⟩

theorem meanTime_upper {q : ℕ} (hq : 1<(q:ℝ)) : meanTime q≤2+6/Real.log q := by
  have h := (prefix_error hq 1).2
  have he : prefixMean (roughPrimes q) (logTime q) 1=meanTime q :=
    Finset.sum_congr rfl (fun p hp => by rw [cut,if_pos (time_bounds hq hp).2,mul_one])
  rw [he] at h; norm_num [clipped] at h; linarith

theorem meanTime_le_two {q : ℕ} (hq : 180000≤q) : meanTime q≤2 := by
  have hqr : (1:ℝ)<q := by exact_mod_cast (show 1<q by omega)
  have hsub : roughPrimes q ⊆ (q+1).primesBelow := by
    intro p hp; have h := mem_roughPrimes.mp hp
    exact Nat.mem_primesBelow.mpr ⟨by omega,h.2.2⟩
  have hs := Finset.sum_le_sum_of_subset_of_nonneg (f:=fun p : ℕ => Real.log (p:ℝ)/p) hsub
    (fun p hp _ => div_nonneg (Real.log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primesBelow hp).one_lt.le)) (Nat.cast_nonneg _))
  have he : meanTime q*Real.log q = 2*∑ p ∈ roughPrimes q,Real.log (p:ℝ)/p := by
    rw [meanTime,Finset.sum_mul,Finset.mul_sum]
    apply Finset.sum_congr rfl; intro p hp
    have hn : (p:ℝ)≠0 := by exact_mod_cast (mem_roughPrimes.mp hp).2.2.ne_zero
    unfold logTime; field_simp [hn,(Real.log_pos hqr).ne'] <;> ring
  apply le_of_mul_le_mul_right _ (Real.log_pos hqr)
  linarith only [he,hs,Pass100.prime_log_mass_upper hq]

/-- An upper-tail recurrence for the actual finite normalized sieve sum. -/
theorem arithmetic_tail {q : ℕ} (hq : 1<(q:ℝ)) (x : ℝ) :
    x*(1-arithmetic q x)≤meanTime q*(1-arithmetic q (x-1)) := by
  have hp (p : ℕ) (h : p∈roughPrimes q) : 3≤p := by have := (mem_roughPrimes.mp h).2.1; omega
  have h := tail_step hp (t:=logTime q) (fun _ h => time_bounds hq h) x
  have he (y : ℝ) : cdf (roughPrimes q) (logTime q) y=arithmetic q y := cdf_eq_normalized hp hq y
  rw [he,he] at h; exact h

theorem arithmetic_tail_two {q : ℕ} (hq : 180000≤q) (x : ℝ) :
    x*(1-arithmetic q x)≤2*(1-arithmetic q (x-1)) := by
  have hqr : (1:ℝ)<q := by exact_mod_cast (show 1<q by omega)
  have hp (p : ℕ) (h : p∈roughPrimes q) : 3≤p := by have := (mem_roughPrimes.mp h).2.1; omega
  exact (arithmetic_tail hqr x).trans (mul_le_mul_of_nonneg_right (meanTime_le_two hq)
    (sub_nonneg.mpr (normalizedJ_bounds hp _).2))

end
end TwinJacobsthal.Pass108
