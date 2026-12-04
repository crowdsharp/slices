import TwinJacobsthal.Pass115Seed
import TwinJacobsthal.Pass112Kernel

set_option maxHeartbeats 2000000
namespace TwinJacobsthal.Pass115
open Goldbach Goldbach.LogDP Goldbach.ArithmeticSupports Pass107 Pass108 Pass112
noncomputable section

theorem seeded_cubic_tail {q : ℕ} (hq : 1 < (q:ℝ)) {k a : ℝ}
    (hk : 4 ≤ k) (ha : 1 ≤ a) :
    cubicDenominator k*a^3*(1-arithmetic q (k*a)) ≤ 64/9 := by
  have hqP (p : ℕ) (h : p ∈ roughPrimes q) : 3 ≤ p := by
    have := (mem_roughPrimes.mp h).2.1
    omega
  have hJ : 0 ≤ 1-arithmetic q (k*a) :=
    sub_nonneg.mpr (normalizedJ_bounds hqP _).2
  have hka : 3 ≤ k*a := by nlinarith
  have h := shifted_tail_product hq (y:=k*a-3) (by linarith) 3
  norm_num only [shiftProduct,Finset.prod_range_succ,Finset.prod_range_zero,Nat.cast_ofNat,
    Nat.cast_zero,Nat.cast_one,one_mul,add_zero] at h
  rw [show k*a-3+3=k*a by ring] at h
  have hbase : 1-arithmetic q (k*a-3) ≤ 8/9 := by
    have hn := arithmetic_seed_from_one hq (show 1 ≤ k*a-3 by nlinarith)
    linarith only [hn]
  have hprod : ((k-2)*a)*((k-1)*a)*(k*a) ≤
      (k*a-3+1)*(k*a-3+1+1)*(k*a-3+2+1) := by
    apply mul_le_mul _ (by linarith) (by linarith)
      (mul_nonneg (by linarith) (by linarith))
    exact mul_le_mul (by nlinarith) (by nlinarith)
      (mul_nonneg (by linarith) (by linarith)) (by linarith)
  have hm := mul_le_mul_of_nonneg_right hprod hJ
  have he : ((k-2)*a)*((k-1)*a)*(k*a) = cubicDenominator k*a^3 := by
    unfold cubicDenominator
    ring
  rw [he] at hm
  linarith only [hm,h,hbase]

theorem seeded_cubic_inverse {q : ℕ} (hq : 1 < (q:ℝ)) {k a : ℝ}
    (hk : 4 ≤ k) (ha : 1 ≤ a) (hd : 8 < cubicDenominator k) :
    a^3*(1/arithmetic q (k*a)-1) ≤ (64/9)/(cubicDenominator k-64/9) := by
  let J := arithmetic q (k*a)
  have hjp : 0 < J := Pass112.arithmetic_pos_at hq (by linarith) ha hd
  have ht := seeded_cubic_tail hq hk ha
  change cubicDenominator k*a^3*(1-J) ≤ 64/9 at ht
  have hp : 1 ≤ a^3 := one_le_pow₀ ha
  have hqP (p : ℕ) (h : p ∈ roughPrimes q) : 3 ≤ p := by
    have := (mem_roughPrimes.mp h).2.1
    omega
  have hJ : 0 ≤ 1-J := sub_nonneg.mpr (normalizedJ_bounds hqP _).2
  have hm := mul_le_mul_of_nonneg_right hp hJ
  change a^3*(1/J-1) ≤ _
  apply (le_div_iff₀ (show 0 < cubicDenominator k-64/9 by linarith)).mpr
  apply le_of_mul_le_mul_right _ hjp
  have he : (a^3*(1/J-1)*(cubicDenominator k-64/9))*J =
      (cubicDenominator k-64/9)*a^3*(1-J) := by
    field_simp [hjp.ne']
    ring
  rw [he]
  nlinarith only [ht,hm]


end
end TwinJacobsthal.Pass115
