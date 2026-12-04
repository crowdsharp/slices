import TwinJacobsthal.Pass110TailKernel

set_option maxHeartbeats 2000000
namespace TwinJacobsthal.Pass111
open Goldbach Goldbach.LogDP Goldbach.ArithmeticSupports Pass107 Pass108
noncomputable section

theorem five_tail {q : ℕ} (hq : 1 < (q:ℝ)) {s : ℝ} (hs : 5 ≤ s) :
    1-arithmetic q s ≤ 2/15 := by
  have ht := tail_at_five_all hq
  have hm := arithmetic_mono hq.le hs
  linarith only [ht,hm]

theorem cubic_inverse_five {q : ℕ} (hq : 1 < (q:ℝ)) {a : ℝ} (ha : 1 ≤ a) :
    a^3*(1/arithmetic q (5*a)-1) ≤ 2/13 := by
  let J := arithmetic q (5*a)
  have hqP (p : ℕ) (h : p ∈ roughPrimes q) : 3 ≤ p := by
    have := (mem_roughPrimes.mp h).2.1
    omega
  have hJ : 0 ≤ 1-J := sub_nonneg.mpr (normalizedJ_bounds hqP _).2
  have htop := five_tail hq (show 5 ≤ 5*a by linarith)
  change 1-J ≤ 2/15 at htop
  have hjp : 0 < J := by linarith only [htop]
  have h := shifted_tail_product hq (y:=5*a-3) (by linarith) 3
  norm_num only [shiftProduct,Finset.prod_range_succ,Finset.prod_range_zero,Nat.cast_ofNat,
    Nat.cast_zero,Nat.cast_one,one_mul,add_zero] at h
  rw [show 5*a-3+3=5*a by ring] at h
  have hbase : 1-arithmetic q (5*a-3) ≤ 1 := by
    have hn := (normalizedJ_bounds hqP ((q:ℝ)^(5*a-3))).1
    change 0 ≤ arithmetic q (5*a-3) at hn
    linarith only [hn]
  have hprod : (3*a)*(4*a)*(5*a) ≤ (5*a-3+1)*(5*a-3+1+1)*(5*a-3+2+1) := by
    apply mul_le_mul _ (by linarith) (by linarith)
      (by nlinarith [mul_nonneg (show 0 ≤ 5*a-3+1 by linarith) (show 0 ≤ 5*a-3+1+1 by linarith)])
    exact mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
  have he : 60*a^3*(1-J) ≤ 8 := by
    have hm := mul_le_mul_of_nonneg_right hprod hJ
    change _*(1-J) ≤ _ at h
    linarith only [hm,h,hbase]
  change a^3*(1/J-1) ≤ _
  apply le_of_mul_le_mul_right _ hjp
  have eqn : a^3*(1/J-1)*J = a^3*(1-J) := by field_simp [hjp.ne']
  rw [eqn]
  linarith only [he,htop]

theorem level_five {p : ℕ} {z : ℝ} (hp : 1 < (p:ℝ)) (hz : 0 < z) :
    (p:ℝ)^(5*(Real.log z/Real.log p)) = z^5 := by
  rw [Real.rpow_def_of_pos (by linarith : 0 < (p:ℝ))]
  have E : Real.log p*(5*(Real.log z/Real.log p)) = 5*Real.log z := by
    field_simp [(Real.log_pos hp).ne']
  rw [E,show (5:ℝ)*Real.log z=(5:ℕ)*Real.log z by norm_num,Real.exp_nat_mul,Real.exp_log hz]

theorem normalizedJ_five_pos {z : ℝ} (hz : 19 ≤ z) {p : ℕ}
    (hp : p ∈ roughPrimes ⌈z⌉₊) : 0 < normalizedJ (roughPrimes p) (z^5) := by
  have h := mem_roughPrimes.mp hp
  have hpr : (1:ℝ) < p := by exact_mod_cast (show 1 < p by omega)
  have hpz : (p:ℝ) < z := Nat.lt_ceil.mp h.1
  have lp := Real.log_pos hpr
  have ha : 1 ≤ Real.log z/Real.log p :=
    (one_le_div lp).mpr (Real.log_le_log (by linarith) hpz.le)
  have ht := five_tail hpr (show 5 ≤ 5*(Real.log z/Real.log p) by linarith)
  unfold arithmetic at ht
  rw [level_five hpr (by linarith : 0 < z)] at ht
  linarith only [ht]

end
end TwinJacobsthal.Pass111
