import TwinJacobsthal.Pass111FiveKernel

set_option maxHeartbeats 2000000
namespace TwinJacobsthal.Pass112
open Goldbach Goldbach.LogDP Goldbach.ArithmeticSupports Pass107 Pass108
noncomputable section

def cubicDenominator (k : ℝ) : ℝ := k*(k-1)*(k-2)

theorem cubic_tail_at {q : ℕ} (hq : 1 < (q:ℝ)) {k a : ℝ}
    (hk : 3 ≤ k) (ha : 1 ≤ a) :
    cubicDenominator k*a^3*(1-arithmetic q (k*a)) ≤ 8 := by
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
  have hbase : 1-arithmetic q (k*a-3) ≤ 1 := by
    have hn := (normalizedJ_bounds hqP ((q:ℝ)^(k*a-3))).1
    change 0 ≤ arithmetic q (k*a-3) at hn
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

theorem arithmetic_pos_at {q : ℕ} (hq : 1 < (q:ℝ)) {k a : ℝ}
    (hk : 3 ≤ k) (ha : 1 ≤ a) (hd : 8 < cubicDenominator k) :
    0 < arithmetic q (k*a) := by
  have ht := cubic_tail_at hq hk ha
  have hp : 1 ≤ a^3 := one_le_pow₀ ha
  have hqP (p : ℕ) (h : p ∈ roughPrimes q) : 3 ≤ p := by
    have := (mem_roughPrimes.mp h).2.1
    omega
  have hJ : 0 ≤ 1-arithmetic q (k*a) :=
    sub_nonneg.mpr (normalizedJ_bounds hqP _).2
  have hm := mul_le_mul_of_nonneg_right hp hJ
  have hmD := mul_le_mul_of_nonneg_left hm (show 0 ≤ cubicDenominator k by linarith)
  nlinarith only [ht,hmD,hd]

theorem cubic_inverse_at {q : ℕ} (hq : 1 < (q:ℝ)) {k a : ℝ}
    (hk : 3 ≤ k) (ha : 1 ≤ a) (hd : 8 < cubicDenominator k) :
    a^3*(1/arithmetic q (k*a)-1) ≤ 8/(cubicDenominator k-8) := by
  let J := arithmetic q (k*a)
  have hjp : 0 < J := arithmetic_pos_at hq hk ha hd
  have ht := cubic_tail_at hq hk ha
  change cubicDenominator k*a^3*(1-J) ≤ 8 at ht
  have hp : 1 ≤ a^3 := one_le_pow₀ ha
  have hqP (p : ℕ) (h : p ∈ roughPrimes q) : 3 ≤ p := by
    have := (mem_roughPrimes.mp h).2.1
    omega
  have hJ : 0 ≤ 1-J := sub_nonneg.mpr (normalizedJ_bounds hqP _).2
  have hm := mul_le_mul_of_nonneg_right hp hJ
  change a^3*(1/J-1) ≤ _
  apply (le_div_iff₀ (show 0 < cubicDenominator k-8 by linarith)).mpr
  apply le_of_mul_le_mul_right _ hjp
  have he : (a^3*(1/J-1)*(cubicDenominator k-8))*J =
      (cubicDenominator k-8)*a^3*(1-J) := by
    field_simp [hjp.ne']
    ring
  rw [he]
  nlinarith only [ht,hm]

theorem level_real {p : ℕ} {z k : ℝ} (hp : 1 < (p:ℝ)) (hz : 0 < z) :
    (p:ℝ)^(k*(Real.log z/Real.log p)) = z^k := by
  rw [Real.rpow_def_of_pos (by linarith : 0 < (p:ℝ)), Real.rpow_def_of_pos hz]
  congr 1
  field_simp [(Real.log_pos hp).ne']
  ring

theorem normalizedJ_at_pos {z k : ℝ} (hz : 19 ≤ z)
    (hk : 3 ≤ k) (hd : 8 < cubicDenominator k) {p : ℕ}
    (hp : p ∈ roughPrimes ⌈z⌉₊) : 0 < normalizedJ (roughPrimes p) (z^k) := by
  have h := mem_roughPrimes.mp hp
  have hpr : (1:ℝ) < p := by exact_mod_cast (show 1 < p by omega)
  have hpz : (p:ℝ) < z := Nat.lt_ceil.mp h.1
  have lp := Real.log_pos hpr
  have ha : 1 ≤ Real.log z/Real.log p :=
    (one_le_div lp).mpr (Real.log_le_log (by linarith) hpz.le)
  have ht := arithmetic_pos_at hpr hk ha hd
  unfold arithmetic at ht
  rw [level_real hpr (by linarith : 0 < z)] at ht
  exact ht

end
end TwinJacobsthal.Pass112
