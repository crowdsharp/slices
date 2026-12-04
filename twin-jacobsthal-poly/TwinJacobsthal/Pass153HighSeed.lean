import TwinJacobsthal.Pass152InitialCount

namespace TwinJacobsthal.Pass153
open Goldbach.ArithmeticSupports Pass103 Pass107 Pass124 Pass128 Pass129 Pass134 Pass137 Pass138 Pass139
open Pass142 Pass143 Pass102.DPMesh
noncomputable section
set_option maxHeartbeats 6000000
set_option maxRecDepth 16000

def highSeedCost (b : ℕ) : ℕ :=
  if b < 257 then
    let t := 1000969000000000 - Pass102.J0Mesh.lower (32*(b-1))
    roundUp (D*t) (10^15-t)
  else if b ≤ 717 then Pass143.highSeedExcess b else Pass146.seedExcess b

private def lowNodeCheck (k : ℕ) : Bool :=
  let l := Pass102.J0Mesh.lower (32*(65+k-1))
  decide (969000000000 < l ∧ l ≤ 1000969000000000)

private theorem low_node_checks : (List.range 192).all lowNodeCheck = true := by decide +kernel

private theorem low_node_bounds {b : ℕ} (hb : 65 ≤ b) (ht : b < 257) :
    969000000000 < Pass102.J0Mesh.lower (32*(b-1)) ∧
      Pass102.J0Mesh.lower (32*(b-1)) ≤ 1000969000000000 := by
  have he : 65+(b-65)=b := by omega
  simpa only [lowNodeCheck,he,decide_eq_true_eq] using
    List.all_eq_true.mp low_node_checks (b-65) (List.mem_range.mpr (by omega))

private theorem seed_from_tick {z : ℝ} (hz₆ : Real.exp 6000 ≤ z) {b Q t : ℕ}
    (hb : 65 ≤ b) (ht : b ≤ 717) (htick : t < Q)
    (hT : 1-arithmetic ⌈z⌉₊ (((b:ℝ)-1)/64) ≤ (t:ℝ)/Q) :
    scaledMain D z (strictSeed z (Pass146.shortLevel z b)).upper.weights ≤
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
  have hs : z^v ≤ Real.sqrt (Pass146.shortLevel z b) := by
    apply (Real.le_sqrt (Real.rpow_nonneg hz₀.le _) (Real.rpow_nonneg hz₀.le _)).mpr
    rw [← Real.rpow_natCast,← Real.rpow_mul hz₀.le]
    apply Real.rpow_le_rpow_of_exponent_le hz₁.le
    dsimp [Pass146.shortLevel,v,u]
    linarith
  have hpow := Pass131.ceiling_power_margin hz₆ hu (by norm_num : (0:ℝ) ≤ 1/500) hmargin
  have hscale : (0:ℝ) < Q := by exact_mod_cast (show 0 < Q by omega)
  have hE : eps < 1 := (div_lt_one hscale).mpr (by exact_mod_cast htick)
  have h := strict_seed_from_arithmetic (hz₁.trans_le (Nat.le_ceil z)) hu (hpow.trans_le hs) hE hT
  rw [strict_primes_ceiling,sieveV_ceiling] at h
  have hx : 1 < Real.sqrt (Pass146.shortLevel z b) := (Real.one_lt_rpow hz₁ hv).trans_le hs
  have hf : (strictSeed z (Pass146.shortLevel z b)).upper.main =
      1/selbergG2 (strictSievePrimes z) (Real.sqrt (Pass146.shortLevel z b)) := by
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


private theorem low_at_high_cutoff {z : ℝ} (hz : Real.exp 600000+1 ≤ z) {b : ℕ}
    (hb : 65 ≤ b) (ht : b < 257) :
    scaledMain D z (strictSeed z (Pass146.shortLevel z b)).upper.weights ≤ (D:ℝ)+highSeedCost b := by
  have hz₆ : Real.exp 6000 ≤ z := (Real.exp_le_exp.mpr
    (by norm_num : (6000:ℝ) ≤ 600000)).trans (by linarith)
  let u := ((b:ℝ)-1)/64
  let l := Pass102.J0Mesh.lower (32*(b-1))
  let t : ℕ := 1000969000000000-l
  have hbu : (65:ℝ) ≤ b := by exact_mod_cast hb
  have hu : 0 ≤ u := by unfold u; linarith
  have hnode := model_nodes (32*(b-1)) (by omega)
  have hcast : ((32*(b-1):ℕ):ℝ)/Pass102.J0Mesh.grid = u := by
    unfold Pass102.J0Mesh.grid u
    rw [Nat.cast_mul,Nat.cast_sub (show 1 ≤ b by omega)]
    push_cast
    ring
  rw [hcast] at hnode
  have hu₅ : u ≤ 5 := by
    have hbr : (b:ℝ) ≤ 256 := by exact_mod_cast (show b ≤ 256 by omega)
    unfold u
    linarith
  have hg := (abs_le.mp (arithmetic_high_through_five (hz.trans (Nat.le_ceil z)) hu hu₅)).1
  have ⟨hl₀,hl₁⟩ := low_node_bounds hb ht
  change 969000000000 < l at hl₀
  change l ≤ 1000969000000000 at hl₁
  have htick : t < 10^15 := by dsimp [t]; omega
  have hT : 1-arithmetic ⌈z⌉₊ u ≤ (t:ℝ)/((10^15:ℕ):ℝ) := by
    dsimp only [t]
    rw [Nat.cast_sub hl₁]
    have hm := hnode.1
    change (l:ℝ)/(Pass102.J0Mesh.scale:ℝ) ≤ Pass103.model coefficient u at hm
    norm_num [Pass102.J0Mesh.scale] at hm ⊢
    linarith only [hm,hg]
  simpa only [highSeedCost,if_pos ht,l,t] using
    seed_from_tick (Q:=10^15) hz₆ hb (by omega) htick hT

/-- The high-cutoff main estimate uses the same leaf weights as the
lower-cutoff height schedule. -/
theorem high_seed_main {z : ℝ} (hz : Real.exp 600000+1 ≤ z) {b : ℕ}
    (hb : 65 ≤ b) (ht : b ≤ 975) :
    scaledMain D z (strictSeed z (Pass146.shortLevel z b)).upper.weights ≤ (D:ℝ)+highSeedCost b := by
  by_cases hlo : b < 257
  · exact low_at_high_cutoff hz hb hlo
  have hz₆ : Real.exp 6000 ≤ z := (Real.exp_le_exp.mpr
    (by norm_num : (6000:ℝ) ≤ 600000)).trans (by linarith)
  by_cases hmid : b ≤ 717
  · let d := b-257
    have h := high_tail_node_bound (hz.trans (Nat.le_ceil z)) (d:=d) (by dsimp [d]; omega)
    have he : tailNode d = ((b:ℝ)-1)/64 := by
      unfold tailNode d
      have ha : (256+(b-257):ℕ)+1=b := by omega
      have har : ((256+(b-257):ℕ):ℝ)+1=b := by exact_mod_cast ha
      linarith
    rw [he] at h
    have hT : 1-arithmetic ⌈z⌉₊ (((b:ℝ)-1)/64) ≤ (highTailTick d:ℝ)/tailScale := h
    have htick := (high_tail_tick_le (d:=d) (by dsimp [d]; omega)).1
    simpa only [highSeedCost,if_neg hlo,if_pos hmid,Pass143.highSeedExcess,d] using
      seed_from_tick hz₆ hb hmid htick hT
  · simpa only [highSeedCost,if_neg hlo,if_neg hmid] using Pass146.short_seed_main hz₆ hb ht

private def seedComparison (k : ℕ) : Bool :=
  decide (1 ≤ highSeedCost (65+k) ∧ highSeedCost (65+k) ≤ Pass146.seedExcess (65+k))

private theorem seedComparisons : (List.range 911).all seedComparison = true := by decide +kernel

theorem high_seed_budget_bounds {b : ℕ} (hb : 65 ≤ b) (ht : b ≤ 975) :
    1 ≤ highSeedCost b ∧ highSeedCost b ≤ Pass146.seedExcess b := by
  have he : 65+(b-65)=b := by omega
  simpa only [seedComparison,he,decide_eq_true_eq] using
    List.all_eq_true.mp seedComparisons (b-65) (List.mem_range.mpr (by omega))

theorem high_anchor_budget_688 : highSeedCost 688 = 15051 ∧ Pass146.seedExcess 688 = 22752 := by
  decide +kernel

end
end TwinJacobsthal.Pass153
