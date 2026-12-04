import TwinJacobsthal.Pass139BlockTransfer
import TwinJacobsthal.Pass138TailGrid
import TwinJacobsthal.Pass138ShortChild
import TwinJacobsthal.Pass137BranchHeights

namespace TwinJacobsthal.Pass139
open Goldbach.ArithmeticSupports Pass107 Pass124 Pass126 Pass127 Pass128 Pass129 Pass134 Pass137 Pass138
open Pass102.DPMesh
noncomputable section
set_option maxHeartbeats 4000000

def shortLevel (z : ℝ) (b : ℕ) : ℝ := z^((b:ℝ)/32-1/250)

theorem short_level_le_grid {z : ℝ} (hz : 1 ≤ z) (b : ℕ) :
    shortLevel z b ≤ z^(((32*b:ℕ):ℝ)/1024) := by
  apply Real.rpow_le_rpow_of_exponent_le hz
  push_cast
  linarith

private theorem short_seed_at_tail {z : ℝ} (hz : Real.exp 6000 ≤ z) {b : ℕ}
    (hb : 517 ≤ b) (ht : b ≤ 717) :
    scaledMain D z (strictSeed z (shortLevel z b)).upper.weights ≤ (D:ℝ)+seedExcess b := by
  let d := b-257
  let u := ((b:ℝ)-1)/64
  let v := u+1/500
  let eps := (tailTick d:ℝ)/tailScale
  have hmargin : u < 6000*(1/500:ℝ) := by
    have hbr : (b:ℝ) ≤ 717 := by exact_mod_cast ht
    unfold u
    linarith
  have hbu : (517:ℝ) ≤ b := by exact_mod_cast hb
  have hu : 0 ≤ u := by unfold u; linarith
  have hv : 0 < v := by unfold v; linarith
  have hz₁ : 1 < z := by linarith [Real.add_one_le_exp (6000:ℝ)]
  have hz₀ : 0 < z := by linarith
  have hs : z^v ≤ Real.sqrt (shortLevel z b) := by
    apply (Real.le_sqrt (Real.rpow_nonneg hz₀.le _) (Real.rpow_nonneg hz₀.le _)).mpr
    rw [← Real.rpow_natCast,← Real.rpow_mul hz₀.le]
    apply Real.rpow_le_rpow_of_exponent_le hz₁.le
    dsimp [v,u]
    push_cast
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
  have htick : tailTick d < tailScale := seed_tail_lt_scale hb ht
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
    simp only [seedExcess,if_pos ht,d]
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

theorem short_seed_main {z : ℝ} (hz : Real.exp 6000 ≤ z) {b : ℕ}
    (hb : 517 ≤ b) (ht : b ≤ 975) :
    scaledMain D z (strictSeed z (shortLevel z b)).upper.weights ≤ (D:ℝ)+seedExcess b := by
  by_cases h : b ≤ 717
  · exact short_seed_at_tail hz hb h
  have hge : 718 ≤ b := by omega
  have hj : 22950 ≤ 32*b-8 := by omega
  have hs : z^(((32*b-8:ℕ):ℝ)/1024) ≤ shortLevel z b := by
    apply Real.rpow_le_rpow_of_exponent_le (by linarith [Real.add_one_le_exp (6000:ℝ)])
    rw [Nat.cast_sub (show 8 ≤ 32*b by omega)]
    push_cast
    linarith
  have hmain : scaledMain D z (strictSeed z (z^(((32*b-8:ℕ):ℝ)/1024))).upper.weights ≤ upper (32*b-8) := by
    by_cases hmid : 32*b-8 < 23855
    · exact high_middle_seed_scaled hz hj hmid
    · exact upper_grid_from_23855 hz (by omega) (by omega)
  have hcost : (upper (32*b-8):ℝ) = (D:ℝ)+seedExcess b := by
    rw [seedExcess,if_neg h,← Nat.cast_add]
    exact congrArg (fun n : ℕ => (n:ℝ)) (Nat.add_sub_of_le (seed_high_ge_D hge ht)).symm
  rw [← hcost]
  exact (strictSeed_scaled_upper_antitone z D (Nat.cast_nonneg _) hs).trans hmain

theorem block_branch_logs {z : ℝ} (hz : 1 < z) {i b p : ℕ} (hi : 0 < i) (hb : 0 < b)
    (hp : p ∈ primeBin (blockCut z i (b+1)) (blockCut z i b)) :
    (i:ℝ)*Real.log z ≤ ((b:ℝ)+1)*Real.log (p:ℝ) ∧
      (b:ℝ)*Real.log (p:ℝ) < (i:ℝ)*Real.log z := by
  have hlo := (log_scale_above_mesh hz (show 0 < 32*i by omega) (show 0 < 32*(b+1) by omega)
    (mem_primeBin.mp hp).2.1).2
  push_cast at hlo
  have hp₀ : (0:ℝ) < p := by exact_mod_cast (mem_primeBin.mp hp).1.pos
  have h := Real.log_lt_log hp₀ (mem_primeBin.mp hp).2.2
  unfold blockCut meshCut at h
  rw [Real.log_rpow (by linarith : 0 < z),div_mul_eq_mul_div] at h
  have hb₀ : (0:ℝ) < ((32*b:ℕ):ℝ) := by positivity
  have hhi := (lt_div_iff₀ hb₀).mp h
  push_cast at hhi
  constructor <;> nlinarith only [hlo,hhi]

def meshIndex (z : ℝ) (i p : ℕ) : ℕ :=
  ⌈(i:ℝ)*Real.log z/Real.log (p:ℝ)⌉₊-1

private theorem mesh_index_of_ratio {z : ℝ} {i b p : ℕ} (hp : p.Prime)
    (h₁ : (i:ℝ)*Real.log z ≤ ((b:ℝ)+1)*Real.log (p:ℝ))
    (h₂ : (b:ℝ)*Real.log (p:ℝ) < (i:ℝ)*Real.log z) :
    meshIndex z i p=b := by
  have hl : 0 < Real.log (p:ℝ) := Real.log_pos (by exact_mod_cast hp.one_lt)
  have ha := Nat.lt_ceil.mpr ((lt_div_iff₀ hl).mpr h₂)
  have hb := Nat.ceil_le.mpr (show (i:ℝ)*Real.log z/Real.log (p:ℝ) ≤ ((b+1:ℕ):ℝ) by
    push_cast
    exact (div_le_iff₀ hl).mpr h₁)
  unfold meshIndex
  omega

theorem block_index_eq {z : ℝ} (hz : 1 < z) {i b p : ℕ} (hi : 0 < i) (hb : 0 < b)
    (hp : p ∈ primeBin (blockCut z i (b+1)) (blockCut z i b)) :
    meshIndex z i p=b := by
  have h := block_branch_logs hz hi hb hp
  exact mesh_index_of_ratio (mem_primeBin.mp hp).1 h.1 h.2

theorem fine_index_eq {z : ℝ} (hz : 1 < z) {i k p : ℕ} (hi : 0 < i) (hk : 0 < k)
    (hp : p ∈ primeBin (meshCut z i (k+1)) (meshCut z i k)) :
    meshIndex z i p=k := by
  have h := branch_log_interval hz hi hk hp
  have hk₀ : (0:ℝ) < k := by exact_mod_cast hk
  apply mesh_index_of_ratio (mem_primeBin.mp hp).1
  · have he := (div_le_iff₀ (by positivity : (0:ℝ)<(k:ℝ)+1)).mp
      (by simpa only [div_mul_eq_mul_div] using h.1)
    simpa only [mul_comm (Real.log (p:ℝ))] using he
  · have h₂ := (lt_div_iff₀ hk₀).mp (by simpa only [div_mul_eq_mul_div] using h.2)
    simpa only [mul_comm (k:ℝ)] using h₂

theorem block_child_level {z : ℝ} (hz : 1 < z) {i b p : ℕ} (hi : 0 < i) (hb : 32 ≤ b)
    (hp : p ∈ primeBin (blockCut z i (b+1)) (blockCut z i b)) :
    (p:ℝ)^(((b-32:ℕ):ℝ)/32) ≤ dividedLevel z (32*i) p := by
  have hp₁ := (mem_primeBin.mp hp).1.one_lt
  have h := (block_branch_logs hz hi (by omega) hp).2
  have hl := Real.log_pos (by exact_mod_cast hp₁ : (1:ℝ) < p)
  have h' := (lt_div_iff₀ hl).mpr h
  unfold dividedLevel
  rw [divided_level_eq_branch (by linarith : 0 < z) (32*i) hp₁]
  apply Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hp₁.le)
  unfold branchExponent
  rw [Nat.cast_sub hb]
  push_cast
  have h'' : (b:ℝ) ≤ (i:ℝ)*(Real.log z/Real.log p) := by
    rw [← mul_div_assoc]
    exact h'.le
  linarith only [h'']

end
end TwinJacobsthal.Pass139
