import TwinJacobsthal.Pass134UpperChildren
import TwinJacobsthal.Pass134MiddleBandData

namespace TwinJacobsthal.Pass134
open Goldbach.ArithmeticSupports Pass107 Pass124 Pass126 Pass127 Pass128 Pass129 Pass102.DPMesh
noncomputable section
set_option maxHeartbeats 4000000

theorem fourth_log_step : 4*Real.log (1189/1000) ≤ Real.log 2 := by
  have h := Real.log_le_log (by norm_num : (0:ℝ)<(1189/1000)^4)
    (by norm_num : (1189/1000:ℝ)^4≤2)
  rwa [Real.log_pow,Nat.cast_ofNat] at h

theorem fine_quarter_tail {q : ℕ} (hq : Real.exp 6000 ≤ (q:ℝ)) {u : ℝ} (hu : 0 ≤ u)
    (bits : ℕ) (hb : 63/4+(bits:ℝ)*(347/2000) ≤ (32/11)*u) :
    1-arithmetic q u ≤ (1000/1189:ℝ)^bits := by
  have hlog : Real.log (1189/1000) ≤ (347/2000:ℝ) := by
    linarith only [fourth_log_step,Real.log_two_lt_d9]
  calc
    _ ≤ Real.exp (63/4-(32/11)*u) := fine_exponential_tail hq hu
    _ ≤ Real.exp (-((bits:ℝ)*Real.log (1189/1000))) := by
      apply Real.exp_le_exp.mpr
      linarith only [hb,mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg bits)]
    _ = _ := by
      rw [Real.exp_neg,Real.exp_nat_mul,Real.exp_log (by norm_num : (0:ℝ)<1189/1000),← inv_pow]
      norm_num

theorem middle_block_bounds {j : ℕ} (hj : 23855 ≤ j) : 23855 ≤ middleBlock j ∧ middleBlock j ≤ j := by
  have h := Nat.div_mul_le_self (j-23855) 64
  unfold middleBlock
  omega

theorem quarter_bits_positive (j : ℕ) : 0 < quarterBits j := by
  have h : 23855 ≤ middleBlock j := by unfold middleBlock; omega
  unfold quarterBits
  omega

theorem quarter_bits_valid (j : ℕ) :
    63/4+(quarterBits j:ℝ)*(347/2000) ≤ (32/11)*((middleBlock j:ℝ)/2048-1/250) := by
  have h0 : 1387024 ≤ 125*middleBlock j := by unfold middleBlock; omega
  have h := Nat.div_mul_le_self (125*middleBlock j-1387024) 15268
  have h' : ((quarterBits j*15268:ℕ):ℝ) ≤ ((125*middleBlock j-1387024:ℕ):ℝ) := by
    exact_mod_cast h
  rw [Nat.cast_mul,Nat.cast_sub h0,Nat.cast_mul] at h'
  norm_num only [Nat.cast_ofNat] at h'
  linarith only [h']

theorem middle_excess_rounding (j : ℕ) :
    D/(1-(1000/1189:ℝ)^quarterBits j) ≤ ((D+middleExcess j:ℕ):ℝ) := by
  let n := quarterBits j
  let a := 1000^n
  let b := 1189^n
  let c := b-a
  have hab : a < b := pow_lt_pow_left₀ (by decide : (1000:ℕ)<1189) (by decide) (quarter_bits_positive j).ne'
  have hc : 0 < c := Nat.sub_pos_of_lt hab
  have hE : D*a ≤ middleExcess j*c := by
    change D*a ≤ (D*a+c-1)/c*c
    have ht := Nat.mod_add_div (D*a+c-1) c
    have hr := Nat.mod_lt (D*a+c-1) hc
    rw [Nat.mul_comm c] at ht
    omega
  have hc' : (c:ℝ)=(b:ℝ)-(a:ℝ) := Nat.cast_sub hab.le
  have hE' : (D:ℝ)*(a:ℝ) ≤ (middleExcess j:ℝ)*((b:ℝ)-(a:ℝ)) := by
    rw [← hc']
    exact_mod_cast hE
  have hb : (0:ℝ)<b := by exact_mod_cast (Nat.zero_le a).trans_lt hab
  have ht : (1000/1189:ℝ)^n = (a:ℝ)/(b:ℝ) := by dsimp [a,b]; push_cast; rw [div_pow]
  change (D:ℝ)/(1-(1000/1189:ℝ)^n) ≤ _
  rw [ht,show 1-(a:ℝ)/b=((b:ℝ)-(a:ℝ))/b by field_simp, Nat.cast_add]
  apply (div_le_iff₀ (div_pos (sub_pos.mpr (by exact_mod_cast hab)) hb)).mpr
  rw [← mul_div_assoc]
  apply (le_div_iff₀ hb).mpr
  linarith only [hE']

theorem middle_seed_scaled {z : ℝ} (hz : Real.exp 6000 ≤ z) {j : ℕ}
    (hj : 23855 ≤ j) (hju : j < 29696) :
    scaledMain D z (strictSeed z (z^((j:ℝ)/1024))).upper.weights ≤ upper j := by
  let v : ℝ := (middleBlock j:ℝ)/2048
  let u : ℝ := v-1/250
  have hb : (23855:ℝ) ≤ middleBlock j := by exact_mod_cast (middle_block_bounds hj).1
  have hj' : (middleBlock j:ℝ) ≤ j := by exact_mod_cast (middle_block_bounds hj).2
  have hu : 0 ≤ u := by dsimp [u,v]; linarith
  have hv : 0 < v := by dsimp [v]; linarith
  have hz1 : 1 < z := by linarith [Real.add_one_le_exp (6000:ℝ)]
  have hz0 : 0 ≤ z := by linarith
  have hmargin : u < 6000*(1/250:ℝ) := by
    have hj'' : (j:ℝ) ≤ 29696 := by exact_mod_cast hju.le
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
  have hT := fine_quarter_tail hq hu (quarterBits j) (quarter_bits_valid j)
  have ht : (1000/1189:ℝ)^quarterBits j < 1 :=
    pow_lt_one₀ (by norm_num) (by norm_num) (quarter_bits_positive j).ne'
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
  exact hscaled.trans ((middle_excess_rounding j).trans (by exact_mod_cast middle_upper_band_entry hj hju))

theorem upper_grid_from_23855 {z : ℝ} (hz : Real.exp 6000 ≤ z) {j : ℕ}
    (hj : 23855 ≤ j) (hjt : j ≤ 32768) :
    scaledMain D z (strictSeed z (z^((j:ℝ)/1024))).upper.weights ≤ upper j := by
  by_cases h : j < 29696
  · exact middle_seed_scaled hz hj h
  · exact upper_grid_supported hz (Or.inr ⟨by omega,hjt⟩)

theorem divided_seed_from_24879 {z : ℝ} (hz : 1 < z) (hlog : 96000 ≤ Real.log z) {i k p : ℕ}
    (hi : 2048 ≤ i) (hku : k+1 ≤ 32768) (hk : 24879 ≤ k)
    (hp : p ∈ primeBin (meshCut z i (k+1)) (meshCut z i k)) :
    scaledMain D p (strictSeed p (z^((i:ℝ)/1024)/(p:ℝ))).upper.weights ≤ upper (k-1024) := by
  have hlogp := child_height_from_parent (L:=6000) hz (by linarith) hi (by omega) hku hp
  have hp0 : 0 < (p:ℝ) := by exact_mod_cast (mem_primeBin.mp hp).1.pos
  have hpa : Real.exp 6000 ≤ (p:ℝ) := (Real.le_log_iff_exp_le hp0).mp hlogp
  exact strictSeed_child_upper_from_grid hz (by omega) (by omega) hp
    (upper_grid_from_23855 hpa (by omega) (by omega))

theorem divided_selected_from_24879 (cap : BudgetCap) (n : ℕ) (ps : List ℕ) (hn : ps.Nodup)
    (h5 : ∀ p ∈ ps, 5 ≤ p) {z : ℝ} (hz : 1 < z) (hlog : 96000 ≤ Real.log z) {i k p : ℕ}
    (hs : ps.toFinset = strictSievePrimes (p:ℝ))
    (hi : 2048 ≤ i) (hku : k+1 ≤ 32768) (hk : 24879 ≤ k)
    (hp : p ∈ primeBin (meshCut z i (k+1)) (meshCut z i k)) :
    scaledMain D p (iterate cap n ps hn h5 (z^((i:ℝ)/1024)/(p:ℝ))).upper.weights ≤ upper (k-1024) :=
  (selected_main_le_seed cap n ps hn h5 hs _).trans (divided_seed_from_24879 hz hlog hi hku hk hp)

end
end TwinJacobsthal.Pass134
