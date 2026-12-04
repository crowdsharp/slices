import TwinJacobsthal.Pass134MiddleBand
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

namespace TwinJacobsthal.Pass137
open Goldbach.ArithmeticSupports Pass107 Pass124 Pass126 Pass127 Pass128 Pass129 Pass134 Pass102.DPMesh
noncomputable section
set_option maxHeartbeats 15000000
set_option maxRecDepth 30000

def twentiethBits (j : ℕ) : ℕ := (125*j-1387024)*125/217833

def highMiddleExcess (j : ℕ) : ℕ :=
  let n := twentiethBits j
  let a := D*50^n
  let b := 51^n-50^n
  (a+b-1)/b

private theorem high_middle_check :
    (List.range 905).all (fun k => decide
      (D+highMiddleExcess (22950+k) ≤ upper (22950+k))) = true := by decide +kernel

theorem high_middle_entry {j : ℕ} (hj : 22950 ≤ j) (hju : j < 23855) :
    D+highMiddleExcess j ≤ upper j := by
  have h := List.all_eq_true.mp high_middle_check (j-22950) (List.mem_range.mpr (by omega))
  have he : 22950+(j-22950)=j := by omega
  simpa only [he,decide_eq_true_eq] using h

private theorem log_51_50_upper : Real.log (51/50) ≤ (19803/1000000:ℝ) := by
  have h := (abs_le.mp (Real.abs_log_sub_add_sum_range_le
    (x:=(-1/50:ℝ)) (by rw [abs_of_neg (by norm_num)]; norm_num) 3)).2
  norm_num [Finset.sum_range_succ, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 1/50)] at h
  linarith only [h]

private theorem twentieth_bits_positive {j : ℕ} (hj : 22950 ≤ j) : 0 < twentiethBits j := by
  unfold twentiethBits
  omega

private theorem twentieth_bits_valid {j : ℕ} (hj : 22950 ≤ j) :
    63/4+(twentiethBits j:ℝ)*(19803/1000000) ≤ (32/11)*((j:ℝ)/2048-1/250) := by
  have h0 : 1387024 ≤ 125*j := by omega
  have h := Nat.div_mul_le_self ((125*j-1387024)*125) 217833
  have h' : ((twentiethBits j*217833:ℕ):ℝ) ≤ (((125*j-1387024)*125:ℕ):ℝ) := by
    exact_mod_cast h
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_sub h0,Nat.cast_mul] at h'
  norm_num only [Nat.cast_ofNat] at h'
  linarith only [h']

theorem fine_twentieth_tail {q : ℕ} (hq : Real.exp 6000 ≤ (q:ℝ)) {u : ℝ} (hu : 0 ≤ u)
    (bits : ℕ) (hb : 63/4+(bits:ℝ)*(19803/1000000) ≤ (32/11)*u) :
    1-arithmetic q u ≤ (50/51:ℝ)^bits := by
  have hlog : Real.log (51/50) ≤ (19803/1000000:ℝ) := by
    exact log_51_50_upper
  calc
    _ ≤ Real.exp (63/4-(32/11)*u) := fine_exponential_tail hq hu
    _ ≤ Real.exp (-((bits:ℝ)*Real.log (51/50))) := by
      apply Real.exp_le_exp.mpr
      linarith only [hb,mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg bits)]
    _ = _ := by
      rw [Real.exp_neg,Real.exp_nat_mul,Real.exp_log (by norm_num : (0:ℝ)<51/50),← inv_pow]
      norm_num

theorem high_middle_excess_rounding {j : ℕ} (hj : 22950 ≤ j) :
    D/(1-(50/51:ℝ)^twentiethBits j) ≤ ((D+highMiddleExcess j:ℕ):ℝ) := by
  let n := twentiethBits j
  let a := 50^n
  let b := 51^n
  let c := b-a
  have hab : a < b := pow_lt_pow_left₀ (by decide : (50:ℕ)<51) (by decide) (twentieth_bits_positive hj).ne'
  have hc : 0 < c := Nat.sub_pos_of_lt hab
  have hE : D*a ≤ highMiddleExcess j*c := by
    change D*a ≤ (D*a+c-1)/c*c
    have ht := Nat.mod_add_div (D*a+c-1) c
    have hr := Nat.mod_lt (D*a+c-1) hc
    rw [Nat.mul_comm c] at ht
    omega
  have hc' : (c:ℝ)=(b:ℝ)-(a:ℝ) := Nat.cast_sub hab.le
  have hE' : (D:ℝ)*(a:ℝ) ≤ (highMiddleExcess j:ℝ)*((b:ℝ)-(a:ℝ)) := by
    rw [← hc']
    exact_mod_cast hE
  have hb : (0:ℝ)<b := by exact_mod_cast (Nat.zero_le a).trans_lt hab
  have ht : (50/51:ℝ)^n = (a:ℝ)/(b:ℝ) := by dsimp [a,b]; push_cast; rw [div_pow]
  change (D:ℝ)/(1-(50/51:ℝ)^n) ≤ _
  rw [ht,show 1-(a:ℝ)/b=((b:ℝ)-(a:ℝ))/b by field_simp, Nat.cast_add]
  apply (div_le_iff₀ (div_pos (sub_pos.mpr (by exact_mod_cast hab)) hb)).mpr
  rw [← mul_div_assoc]
  apply (le_div_iff₀ hb).mpr
  linarith only [hE']

theorem high_middle_seed_scaled {z : ℝ} (hz : Real.exp 6000 ≤ z) {j : ℕ}
    (hj : 22950 ≤ j) (hju : j < 23855) :
    scaledMain D z (strictSeed z (z^((j:ℝ)/1024))).upper.weights ≤ upper j := by
  let v : ℝ := (j:ℝ)/2048
  let u : ℝ := v-1/250
  have hb : (22950:ℝ) ≤ j := by exact_mod_cast hj
  have hu : 0 ≤ u := by dsimp [u,v]; linarith
  have hv : 0 < v := by dsimp [v]; linarith
  have hz1 : 1 < z := by linarith [Real.add_one_le_exp (6000:ℝ)]
  have hz0 : 0 ≤ z := by linarith
  have hmargin : u < 6000*(1/250:ℝ) := by
    have hj'' : (j:ℝ) ≤ 23855 := by exact_mod_cast hju.le
    dsimp [u,v]
    linarith
  have hm := Pass131.ceiling_power_margin hz hu (by norm_num : (0:ℝ)≤1/250) hmargin
  have he : u+1/250=v := by dsimp [u]; ring
  rw [he] at hm
  let level := z^((j:ℝ)/1024)
  have hs : z^v ≤ Real.sqrt level := by
    apply (Real.le_sqrt (Real.rpow_nonneg hz0 _) (Real.rpow_nonneg hz0 _)).mpr
    rw [← Real.rpow_natCast,← Real.rpow_mul hz0]
    apply Real.rpow_le_rpow_of_exponent_le hz1.le
    dsimp [v]
    linarith
  have hq := hz.trans (Nat.le_ceil z)
  have hq1 : 1 < (⌈z⌉₊:ℝ) := by linarith [Real.add_one_le_exp (6000:ℝ)]
  have hT := fine_twentieth_tail hq hu (twentiethBits j) (twentieth_bits_valid hj)
  have ht : (50/51:ℝ)^twentiethBits j < 1 :=
    pow_lt_one₀ (by norm_num) (by norm_num) (twentieth_bits_positive hj).ne'
  have h := strict_seed_from_arithmetic hq1 hu (hm.trans_le hs) ht hT
  rw [strict_primes_ceiling,sieveV_ceiling] at h
  have hx : 1 < Real.sqrt level := (Real.one_lt_rpow hz1 hv).trans_le hs
  have hf : (strictSeed z level).upper.main =
      1/selbergG2 (strictSievePrimes z) (Real.sqrt level) := by
    unfold strictSeed
    simp only [reindex,seed_upper_formula,Finset.sort_toFinset,if_pos hx]
  change scaledMain D z (strictSeed z level).upper.weights ≤ upper j
  unfold scaledMain
  rw [strictSeed_upper_exact,hf]
  push_cast
  have hscaled := mul_le_mul_of_nonneg_left h (Nat.cast_nonneg D)
  rw [← div_eq_mul_one_div] at hscaled
  exact hscaled.trans ((high_middle_excess_rounding hj).trans (by exact_mod_cast high_middle_entry hj hju))


end
end TwinJacobsthal.Pass137
