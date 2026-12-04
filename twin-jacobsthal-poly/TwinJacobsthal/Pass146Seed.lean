import TwinJacobsthal.Pass143HighTail

namespace TwinJacobsthal.Pass146
open Goldbach.ArithmeticSupports Pass103 Pass107 Pass124 Pass128 Pass129 Pass134 Pass137 Pass138 Pass139 Pass142 Pass102.DPMesh
noncomputable section
set_option maxHeartbeats 6000000
set_option maxRecDepth 10000

/-- Eight grid ticks of level margin, used uniformly at every anchor and leaf. -/
def shortLevel (z : ℝ) (b : ℕ) : ℝ := z^((b:ℝ)/32-1/128)

private def seedScale : ℕ := 10^15

private def shortSeedTick (b : ℕ) : ℕ :=
  1008706000000000 - Pass102.J0Mesh.lower (32*(b-1))

def seedExcess (b : ℕ) : ℕ :=
  if b < 257 then
    roundUp (D*shortSeedTick b) (seedScale-shortSeedTick b)
  else Pass139.seedExcess b

private def seedNodeCheck (k : ℕ) : Bool :=
  let l := Pass102.J0Mesh.lower (32*(65+k-1))
  decide (8706000000000 < l ∧ l ≤ 1008706000000000)

private theorem seed_node_checks : (List.range 192).all seedNodeCheck = true := by
  decide +kernel

private theorem seed_node_bounds {b : ℕ} (hb : 65 ≤ b) (ht : b ≤ 256) :
    8706000000000 < Pass102.J0Mesh.lower (32*(b-1)) ∧
      Pass102.J0Mesh.lower (32*(b-1)) ≤ 1008706000000000 := by
  have he : 65+(b-65)=b := by omega
  simpa only [seedNodeCheck,he,decide_eq_true_eq] using
    List.all_eq_true.mp seed_node_checks (b-65) (List.mem_range.mpr (by omega))

private theorem short_seed_from_tick {z : ℝ} (hz₆ : Real.exp 6000 ≤ z) {b Q t : ℕ}
    (hb : 65 ≤ b) (ht : b ≤ 717) (htick : t < Q)
    (hT : 1-arithmetic ⌈z⌉₊ (((b:ℝ)-1)/64) ≤ (t:ℝ)/Q) :
    scaledMain D z (strictSeed z (shortLevel z b)).upper.weights ≤
      (D:ℝ)+roundUp (D*t) (Q-t) := by
  let u := ((b:ℝ)-1)/64
  let v := u+1/500
  let eps := (t:ℝ)/Q
  have hmargin : u < 6000*(1/500:ℝ) := by
    have hbr : (b:ℝ) ≤ 717 := by exact_mod_cast ht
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
    dsimp [shortLevel,v,u]
    linarith
  have hpow := Pass131.ceiling_power_margin hz₆ hu (by norm_num : (0:ℝ) ≤ 1/500) hmargin
  have hscale : (0:ℝ) < Q := by exact_mod_cast (show 0 < Q by omega)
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
  have hceil := le_roundUp_mul (D*t) (Nat.sub_pos_of_lt htick)
  have hceil' : (D:ℝ)*(t:ℝ) ≤ (roundUp (D*t) (Q-t):ℝ)*((Q:ℝ)-(t:ℝ)) := by
    have hc := (Nat.cast_le (α:=ℝ)).mpr hceil
    rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_sub htick.le] at hc
    exact hc
  have hmul : ((D:ℝ)+(roundUp (D*t) (Q-t):ℝ))*(1-eps)*Q =
      ((D:ℝ)+(roundUp (D*t) (Q-t):ℝ))*((Q:ℝ)-(t:ℝ)) := by
    unfold eps
    field_simp [hscale.ne']
  apply (mul_le_mul_right hscale).mp
  rw [hmul]
  nlinarith only [hceil']


private theorem low_short_seed_main {z : ℝ} (hz₆ : Real.exp 6000 ≤ z) {b : ℕ}
    (hb : 65 ≤ b) (ht : b ≤ 256) :
    scaledMain D z (strictSeed z (shortLevel z b)).upper.weights ≤ (D:ℝ)+seedExcess b := by
  let u := ((b:ℝ)-1)/64
  have hbu : (65:ℝ) ≤ b := by exact_mod_cast hb
  have hu : 0 ≤ u := by unfold u; linarith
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
  have hq := hz₆.trans (Nat.le_ceil z)
  have herror := (abs_le.mp (signed_through_five hq hu hu₅)).1
  have hgap := (arithmetic_signed_gap hq hu₅).1
  have hbounds := seed_node_bounds hb ht
  have htick : shortSeedTick b < seedScale := by
    unfold shortSeedTick seedScale
    omega
  have hT : 1-arithmetic ⌈z⌉₊ u ≤ (shortSeedTick b:ℝ)/seedScale := by
    unfold shortSeedTick
    rw [Nat.cast_sub hbounds.2]
    norm_num [Pass102.J0Mesh.scale,seedScale] at hnode ⊢
    linarith only [hnode.1,herror,hgap]
  simpa only [seedExcess,if_pos (show b < 257 by omega)] using
    short_seed_from_tick hz₆ hb (by omega) htick hT

private theorem tail_short_seed_main {z : ℝ} (hz₆ : Real.exp 6000 ≤ z) {b : ℕ}
    (hb : 257 ≤ b) (ht : b ≤ 717) :
    scaledMain D z (strictSeed z (shortLevel z b)).upper.weights ≤ (D:ℝ)+seedExcess b := by
  let d := b-257
  have h := tail_node_bound (hz₆.trans (Nat.le_ceil z)) (d:=d) (by dsimp [d]; omega)
  have he : tailNode d=((b:ℝ)-1)/64 := by
    unfold tailNode d
    have ha : (256+(b-257):ℕ)+1=b := by omega
    have har : ((256+(b-257):ℕ):ℝ)+1=b := by exact_mod_cast ha
    linarith
  rw [he] at h
  have htick : tailTick d < tailScale := by
    by_cases h₁ : b < 400
    · exact Pass142.early_tail_lt_scale hb h₁
    · by_cases h₂ : b < 517
      · exact Pass140.early_tail_lt_scale (by omega) h₂
      · exact seed_tail_lt_scale (by omega) ht
  simpa only [seedExcess,if_neg (show ¬b < 257 by omega),Pass139.seedExcess,if_pos ht,d] using
    short_seed_from_tick hz₆ (by omega) ht htick h

theorem short_seed_main {z : ℝ} (hz₆ : Real.exp 6000 ≤ z) {b : ℕ}
    (hb : 65 ≤ b) (ht : b ≤ 975) :
    scaledMain D z (strictSeed z (shortLevel z b)).upper.weights ≤ (D:ℝ)+seedExcess b := by
  by_cases h : b < 257
  · exact low_short_seed_main hz₆ hb (by omega)
  by_cases hm : b ≤ 717
  · exact tail_short_seed_main hz₆ (by omega) hm
  have hge : 718 ≤ b := by omega
  have hj : 22950 ≤ 32*b-8 := by omega
  have hs : shortLevel z b = z^(((32*b-8:ℕ):ℝ)/1024) := by
    unfold shortLevel
    rw [Nat.cast_sub (show 8 ≤ 32*b by omega)]
    push_cast
    congr 1
    ring
  have hmain : scaledMain D z (strictSeed z (shortLevel z b)).upper.weights ≤ upper (32*b-8) := by
    rw [hs]
    by_cases hmid : 32*b-8 < 23855
    · exact high_middle_seed_scaled hz₆ hj hmid
    · exact upper_grid_from_23855 hz₆ (by omega) (by omega)
  have hcost : (upper (32*b-8):ℝ) = (D:ℝ)+seedExcess b := by
    rw [seedExcess,if_neg h,Pass139.seedExcess,if_neg hm,← Nat.cast_add]
    exact congrArg (fun n : ℕ => (n:ℝ)) (Nat.add_sub_of_le (seed_high_ge_D hge ht)).symm
  exact hmain.trans_eq hcost

end
end TwinJacobsthal.Pass146
