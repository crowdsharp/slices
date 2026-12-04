import TwinJacobsthal.Pass143HighThroughFive
import TwinJacobsthal.Pass143HighTailData
import TwinJacobsthal.Pass142Seed

namespace TwinJacobsthal.Pass143
open Goldbach.ArithmeticSupports Pass103 Pass107 Pass124 Pass128 Pass129 Pass134 Pass138 Pass139 Pass102.DPMesh
noncomputable section
set_option maxHeartbeats 5000000

def highTickBound (d : ℕ) : ℝ := (highTailTick d:ℝ)/tailScale

/-- A bound at each right endpoint of the finite 64-band tail recurrence. -/
theorem high_tail_node_bound {q : ℕ} (hq : Real.exp 600000+1 ≤ (q:ℝ)) {d : ℕ}
    (ht : d < 462) : tail q (tailNode d) ≤ highTickBound d := by
  have hq₆ : Real.exp 6000 ≤ (q:ℝ) := (Real.exp_le_exp.mpr
    (by norm_num : (6000:ℝ)≤600000)).trans (by linarith)
  have hq1 : (1:ℝ) < q := by linarith [Real.add_one_le_exp (6000:ℝ)]
  induction d using Nat.strong_induction_on with
  | h d ih =>
    by_cases hbase : d ≤ 64
    · have h := model_nodes (8192+32*d) (by omega)
      have he : ((8192+32*d:ℕ):ℝ)/Pass102.J0Mesh.grid=tailNode d := by
        unfold tailNode Pass102.J0Mesh.grid
        push_cast
        ring
      rw [he] at h
      have hu : tailNode d ≤ 5 := by
        have hd : (d:ℝ) ≤ 64 := by exact_mod_cast hbase
        unfold tailNode
        push_cast
        linarith
      have hg := (abs_le.mp (arithmetic_high_through_five hq
        (show 0 ≤ tailNode d by unfold tailNode; positivity) hu)).1
      have hn : (highTailTick d:ℝ)+1000*(Pass102.J0Mesh.lower (8192+32*d):ℝ) =
          1000969000000000000 := by exact_mod_cast high_seed_tick_exact hbase
      unfold highTickBound tail tailScale
      norm_num [Pass102.J0Mesh.scale] at h ⊢
      linarith only [h.1,hg,hn]
    · have hd : 65 ≤ d := by omega
      rcases high_tail_step_data hd ht with hold | hstep
      · have hmono : tailNode (d-1) ≤ tailNode d := by
          unfold tailNode
          exact div_le_div_of_nonneg_right (by exact_mod_cast (show 256+(d-1) ≤ 256+d by omega)) (by norm_num)
        exact ((tail_antitone hq1.le hmono).trans (ih _ (by omega) (by omega))).trans
          (div_le_div_of_nonneg_right (by exact_mod_cast hold) (by positivity))
      have hGrid := tail_grid_step hq₆ (tailNode d) 63
      have he : ∀ k < 64, tailNode d-gridPoint 64 (k+1) = tailNode (d-1-k) := by
        intro k hk
        unfold tailNode gridPoint
        have he : (d-1-k:ℕ)+1+k = d := by omega
        have hc : ((d-1-k:ℕ):ℝ)+1+k=d := by exact_mod_cast he
        push_cast
        linarith
      have hlast : tailNode d-1=tailNode (d-64) := by
        have h := he 63 (by decide)
        norm_num [gridPoint] at h
        simpa only [show d-1-63 = d-64 by omega] using h
      have hsum : (∑ k ∈ Finset.range 64,tail q (tailNode d-gridPoint 64 (k+1))) ≤
          ∑ k ∈ Finset.range 64,highTickBound (d-1-k) := by
        apply Finset.sum_le_sum
        intro k hk
        rw [he k (Finset.mem_range.mp hk)]
        exact ih _ (by omega) (by omega)
      have hb := ih (d-64) (by omega) (by omega)
      change tailNode d*tail q (tailNode d) ≤
        (2/64)*(∑ k ∈ Finset.range 64,tail q (tailNode d-gridPoint 64 (k+1)))+
          tail q (tailNode d-1)/500 at hGrid
      rw [hlast] at hGrid
      have hsum' := mul_le_mul_of_nonneg_left hsum (by norm_num : (0:ℝ) ≤ 2/64)
      have hb' := div_le_div_of_nonneg_right hb (by norm_num : (0:ℝ) ≤ 500)
      have hreal := (Nat.cast_le (α:=ℝ)).mpr hstep
      push_cast at hreal
      have hd₀ : 0 < tailNode d := by unfold tailNode; positivity
      apply le_of_mul_le_mul_left _ hd₀
      have hineq : (2/64)*(∑ k ∈ Finset.range 64,highTickBound (d-1-k)) + highTickBound (d-64)/500 ≤
          tailNode d*highTickBound d := by
        unfold highTickBound tailNode tailScale
        rw [← Finset.sum_div]
        push_cast
        nlinarith only [hreal]
      linarith only [hGrid,hsum',hb',hineq]


def highSeedExcess (b : ℕ) : ℕ :=
  if b ≤ 717 then
    let t := highTailTick (b-257)
    roundUp (D*t) (tailScale-t)
  else seedExcess b

private theorem high_seed_caps : (List.range 461).all (fun k =>
    decide (highSeedExcess (257+k) ≤ seedExcess (257+k))) = true := by decide +kernel

theorem high_seed_excess_le {b : ℕ} (hb : 257 ≤ b) (ht : b ≤ 717) :
    highSeedExcess b ≤ seedExcess b := by
  have he : 257+(b-257)=b := by omega
  simpa only [he,decide_eq_true_eq] using
    List.all_eq_true.mp high_seed_caps (b-257) (List.mem_range.mpr (by omega))

private theorem high_short_seed_from_tail {z : ℝ} (hz : Real.exp 600000+1 ≤ z) {b : ℕ}
    (hb : 257 ≤ b) (ht : b ≤ 717) :
    scaledMain D z (strictSeed z (shortLevel z b)).upper.weights ≤ (D:ℝ)+highSeedExcess b := by
  have hz₆ : Real.exp 6000 ≤ z := (Real.exp_le_exp.mpr
    (by norm_num : (6000:ℝ) ≤ 600000)).trans (by linarith)
  let d := b-257
  let u := ((b:ℝ)-1)/64
  let v := u+1/500
  let eps := (highTailTick d:ℝ)/tailScale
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
  have hpow := Pass131.ceiling_power_margin hz₆ hu (by norm_num : (0:ℝ) ≤ 1/500) hmargin
  have hT := high_tail_node_bound (hz.trans (Nat.le_ceil z)) (d:=d) (by dsimp [d]; omega)
  have he : tailNode d=u := by
    unfold tailNode d u
    have ha : (256+(b-257):ℕ)+1=b := by omega
    have har : ((256+(b-257):ℕ):ℝ)+1=b := by exact_mod_cast ha
    linarith
  rw [he] at hT
  change 1-arithmetic ⌈z⌉₊ u ≤ eps at hT
  have htick : highTailTick d < tailScale := (high_tail_tick_le (d:=d) (by dsimp [d]; omega)).1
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
  have hceil := le_roundUp_mul (D*highTailTick d) (Nat.sub_pos_of_lt htick)
  have hexc : highSeedExcess b = roundUp (D*highTailTick d) (tailScale-highTailTick d) := by
    simp only [highSeedExcess,if_pos ht,d]
  have hceil' : (D:ℝ)*(highTailTick d:ℝ) ≤ (highSeedExcess b:ℝ)*((tailScale:ℝ)-(highTailTick d:ℝ)) := by
    have hc := (Nat.cast_le (α:=ℝ)).mpr hceil
    rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_sub htick.le,← hexc] at hc
    exact hc
  have hmul : ((D:ℝ)+(highSeedExcess b:ℝ))*(1-eps)*tailScale =
      ((D:ℝ)+(highSeedExcess b:ℝ))*((tailScale:ℝ)-(highTailTick d:ℝ)) := by
    unfold eps
    field_simp [hscale.ne']
  apply (mul_le_mul_right hscale).mp
  rw [hmul]
  nlinarith only [hceil']


theorem high_short_seed_main {z : ℝ} (hz : Real.exp 600000+1 ≤ z) {b : ℕ}
    (hb : 257 ≤ b) (ht : b ≤ 975) :
    scaledMain D z (strictSeed z (shortLevel z b)).upper.weights ≤ (D:ℝ)+highSeedExcess b := by
  by_cases hc : b ≤ 717
  · exact high_short_seed_from_tail hz hb hc
  · have hz₆ : Real.exp 6000 ≤ z := (Real.exp_le_exp.mpr
      (by norm_num : (6000:ℝ) ≤ 600000)).trans (by linarith)
    simpa only [highSeedExcess,if_neg hc] using Pass142.short_seed_main_low hz₆ hb ht

end
end TwinJacobsthal.Pass143
