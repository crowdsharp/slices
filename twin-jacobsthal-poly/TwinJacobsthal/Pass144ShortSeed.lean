import TwinJacobsthal.Pass143HighTail

namespace TwinJacobsthal.Pass144
open Goldbach.ArithmeticSupports Pass103 Pass107 Pass124 Pass128 Pass129 Pass134 Pass138 Pass139 Pass142 Pass102.DPMesh
noncomputable section
set_option maxHeartbeats 6000000
set_option maxRecDepth 10000

private def seedScale : ℕ := 10^15

private def shortSeedTick (b : ℕ) : ℕ :=
  1000969000000000 - Pass102.J0Mesh.lower (32*(b-1))

def seedExcess (b : ℕ) : ℕ :=
  if b < 257 then
    roundUp (D*shortSeedTick b) (seedScale-shortSeedTick b)
  else Pass143.highSeedExcess b

private def seedNodeCheck (k : ℕ) : Bool :=
  let l := Pass102.J0Mesh.lower (32*(65+k-1))
  decide (969000000000 < l ∧ l ≤ 1000969000000000)

private theorem seed_node_checks : (List.range 192).all seedNodeCheck = true := by
  decide +kernel

private theorem seed_node_bounds {b : ℕ} (hb : 65 ≤ b) (ht : b ≤ 256) :
    969000000000 < Pass102.J0Mesh.lower (32*(b-1)) ∧
      Pass102.J0Mesh.lower (32*(b-1)) ≤ 1000969000000000 := by
  have he : 65+(b-65)=b := by omega
  simpa only [seedNodeCheck,he,decide_eq_true_eq] using
    List.all_eq_true.mp seed_node_checks (b-65) (List.mem_range.mpr (by omega))

private theorem low_short_seed_main {z : ℝ} (hz : Real.exp 600000+1 ≤ z) {b : ℕ}
    (hb : 65 ≤ b) (ht : b ≤ 256) :
    scaledMain D z (strictSeed z (shortLevel z b)).upper.weights ≤ (D:ℝ)+seedExcess b := by
  have hz₆ : Real.exp 6000 ≤ z := (Real.exp_le_exp.mpr
    (by norm_num : (6000:ℝ) ≤ 600000)).trans (by linarith)
  let u := ((b:ℝ)-1)/64
  let v := u+1/500
  let eps := (shortSeedTick b:ℝ)/seedScale
  have hmargin : u < 6000*(1/500:ℝ) := by
    have hbr : (b:ℝ) ≤ 256 := by exact_mod_cast (show b ≤ 256 by omega)
    unfold u
    linarith
  have hbu : (65:ℝ) ≤ b := by exact_mod_cast hb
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
  have hpow := Pass131.ceiling_power_margin hz₆ hu (by norm_num : (0:ℝ) ≤ 1/500) hmargin
  have hnode := model_nodes (32*(b-1)) (by omega)
  have hbin : (1:ℝ) ≤ b := by exact_mod_cast (show 1 ≤ b by omega)
  have hcast : ((32*(b-1):ℕ):ℝ)/Pass102.J0Mesh.grid = u := by
    unfold Pass102.J0Mesh.grid u
    rw [Nat.cast_mul,Nat.cast_sub (show 1 ≤ b by omega)]
    push_cast
    ring
  rw [hcast] at hnode
  have hu₅ : u ≤ 5 := by
    have hbr : (b:ℝ) ≤ 256 := by exact_mod_cast ht
    unfold u
    linarith
  have herror := (abs_le.mp
    (Pass143.arithmetic_high_through_five (hz.trans (Nat.le_ceil z)) hu hu₅)).1
  have hbounds := seed_node_bounds hb ht
  have htick : shortSeedTick b < seedScale := by
    unfold shortSeedTick seedScale
    omega
  have hscale : (0:ℝ) < seedScale := by norm_num [seedScale]
  have hT : 1-arithmetic ⌈z⌉₊ u ≤ eps := by
    unfold eps shortSeedTick
    rw [Nat.cast_sub hbounds.2]
    norm_num [Pass102.J0Mesh.scale,seedScale] at hnode ⊢
    linarith only [hnode.1,herror]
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
  have hceil := le_roundUp_mul (D*shortSeedTick b) (Nat.sub_pos_of_lt htick)
  have hexc : seedExcess b = roundUp (D*shortSeedTick b) (seedScale-shortSeedTick b) := by
    simp only [seedExcess,if_pos (show b < 257 by omega)]
  have hceil' : (D:ℝ)*(shortSeedTick b:ℝ) ≤ (seedExcess b:ℝ)*((seedScale:ℝ)-(shortSeedTick b:ℝ)) := by
    have hc := (Nat.cast_le (α:=ℝ)).mpr hceil
    rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_sub htick.le,← hexc] at hc
    exact hc
  have hmul : ((D:ℝ)+(seedExcess b:ℝ))*(1-eps)*seedScale =
      ((D:ℝ)+(seedExcess b:ℝ))*((seedScale:ℝ)-(shortSeedTick b:ℝ)) := by
    unfold eps
    field_simp [hscale.ne']
  apply (mul_le_mul_right hscale).mp
  rw [hmul]
  nlinarith only [hceil']


theorem short_seed_main {z : ℝ} (hz : Real.exp 600000+1 ≤ z) {b : ℕ}
    (hb : 65 ≤ b) (ht : b ≤ 975) :
    scaledMain D z (strictSeed z (shortLevel z b)).upper.weights ≤ (D:ℝ)+seedExcess b := by
  by_cases h : b < 257
  · exact low_short_seed_main hz hb (by omega)
  · simpa only [seedExcess,if_neg h] using Pass143.high_short_seed_main hz (by omega) ht

end
end TwinJacobsthal.Pass144
