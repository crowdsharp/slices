import TwinJacobsthal.Pass140Seed
import TwinJacobsthal.Pass142IterateData

namespace TwinJacobsthal.Pass142
open Pass139 Goldbach.ArithmeticSupports Pass107 Pass124 Pass126 Pass127 Pass128 Pass129 Pass134 Pass137 Pass138
open Pass102.DPMesh
noncomputable section
set_option maxHeartbeats 4000000

private theorem short_seed_at_tail {z : ℝ} (hz : Real.exp 6000 ≤ z) {b : ℕ}
    (hb : 257 ≤ b) (ht : b < 400) :
    scaledMain D z (strictSeed z (shortLevel z b)).upper.weights ≤ (D:ℝ)+seedExcess b := by
  let d := b-257
  let u := ((b:ℝ)-1)/64
  let v := u+1/500
  let eps := (tailTick d:ℝ)/tailScale
  have hmargin : u < 6000*(1/500:ℝ) := by
    have hbr : (b:ℝ) ≤ 717 := by exact_mod_cast (show b ≤ 717 by omega)
    unfold u
    linarith
  have hbu : (257:ℝ) ≤ b := by exact_mod_cast hb
  have hu : 0 ≤ u := by unfold u; linarith
  have hv : 0 < v := by unfold v; linarith
  have hz₁ : 1 < z := by linarith [Real.add_one_le_exp (6000:ℝ)]
  have hz₀ : 0 < z := by linarith
  have hs : z^v ≤ Real.sqrt (shortLevel z b) := by
    apply (Real.le_sqrt (Real.rpow_nonneg hz₀.le _) (Real.rpow_nonneg hz₀.le _)).mpr
    rw [← Real.rpow_natCast,← Real.rpow_mul hz₀.le]
    apply Real.rpow_le_rpow_of_exponent_le hz₁.le
    dsimp [v,u]
    linarith
  have hpow := Pass131.ceiling_power_margin hz hu (by norm_num : (0:ℝ) ≤ 1/500) hmargin
  have hT := tail_node_bound (hz.trans (Nat.le_ceil z)) (d:=d) (by dsimp [d]; omega)
  have he : tailNode d=u := by
    unfold tailNode d u
    have ha : (256+(b-257):ℕ)+1=b := by omega
    have har : ((256+(b-257):ℕ):ℝ)+1=b := by exact_mod_cast ha
    linarith
  rw [he] at hT
  change 1-arithmetic ⌈z⌉₊ u ≤ eps at hT
  have htick : tailTick d < tailScale := early_tail_lt_scale hb ht
  have hscale : (0:ℝ) < tailScale := by norm_num [tailScale]
  have hE : eps < 1 := (div_lt_one hscale).mpr (by exact_mod_cast htick)
  have h := strict_seed_from_arithmetic (hz₁.trans_le (Nat.le_ceil z)) hu (hpow.trans_le hs) hE hT
  rw [strict_primes_ceiling,sieveV_ceiling] at h
  have hx : 1 < Real.sqrt (shortLevel z b) := (Real.one_lt_rpow hz₁ hv).trans_le hs
  have hf : (strictSeed z (shortLevel z b)).upper.main =
      1/selbergG2 (strictSievePrimes z) (Real.sqrt (shortLevel z b)) := by
    simp only [strictSeed,reindex,seed_upper_formula,Finset.sort_toFinset,if_pos hx]
  unfold scaledMain
  rw [strictSeed_upper_exact,hf]
  push_cast
  have hscaled := mul_le_mul_of_nonneg_left h (Nat.cast_nonneg D)
  rw [← div_eq_mul_one_div] at hscaled
  apply hscaled.trans
  apply (div_le_iff₀ (by linarith : 0 < 1-eps)).mpr
  have hceil := le_roundUp_mul (D*tailTick d) (Nat.sub_pos_of_lt htick)
  have hexc : seedExcess b = roundUp (D*tailTick d) (tailScale-tailTick d) := by
    simp only [seedExcess,if_pos (show b ≤ 717 by omega),d]
  have hceil' : (D:ℝ)*(tailTick d:ℝ) ≤ (seedExcess b:ℝ)*((tailScale:ℝ)-(tailTick d:ℝ)) := by
    have hc := (Nat.cast_le (α:=ℝ)).mpr hceil
    rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_sub htick.le,← hexc] at hc
    exact hc
  have hmul : ((D:ℝ)+(seedExcess b:ℝ))*(1-eps)*tailScale =
      ((D:ℝ)+(seedExcess b:ℝ))*((tailScale:ℝ)-(tailTick d:ℝ)) := by
    unfold eps
    field_simp [hscale.ne']
  apply (mul_le_mul_right hscale).mp
  rw [hmul]
  nlinarith only [hceil']


theorem short_seed_main_low {z : ℝ} (hz : Real.exp 6000 ≤ z) {b : ℕ}
    (hb : 257 ≤ b) (ht : b ≤ 975) :
    scaledMain D z (strictSeed z (shortLevel z b)).upper.weights ≤ (D:ℝ)+seedExcess b := by
  by_cases h : b < 400
  · exact short_seed_at_tail hz hb h
  · exact Pass140.short_seed_main_extended hz (by omega) ht

end
end TwinJacobsthal.Pass142
