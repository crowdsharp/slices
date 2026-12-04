import TwinJacobsthal.Pass136CubicGrid
import TwinJacobsthal.Pass136PairGain
import TwinJacobsthal.Pass136PairedGridData
import TwinJacobsthal.Pass134MiddleBand
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

namespace TwinJacobsthal.Pass136
open Goldbach.ArithmeticSupports Pass103 Pass104 Pass105 Pass107 Pass128 Pass129 Pass102.DPMesh
noncomputable section
set_option maxHeartbeats 4000000

theorem log_paired_upper {x : ℝ} (hx : 2 ≤ x) (ht : x ≤ 51/20) :
    Real.log x ≤ (6931481808/10^10) - ∑ k ∈ Finset.range 10, (1-x/2)^(k+1)/((k:ℝ)+1) := by
  let y := 1-x/2
  have hy : |y| ≤ 11/40 := by
    apply abs_le.mpr
    dsimp [y]
    constructor <;> linarith
  have ht1 : |y| < 1 := hy.trans_lt (by norm_num)
  have h := (abs_le.mp (Real.abs_log_sub_add_sum_range_le ht1 10)).2
  have hr : |y|^(10+1)/(1-|y|) ≤ 1/10^6 :=
    (div_le_div₀ (by positivity) (pow_le_pow_left₀ (abs_nonneg _) hy _) (by linarith)
      (show 1-(11/40:ℝ) ≤ 1-|y| by linarith)).trans (by norm_num)
  have hp := h.trans hr
  rw [show 1-y=x/2 by dsimp [y]; ring,Real.log_div (by linarith : x≠0) (by norm_num)] at hp
  change (∑ k ∈ Finset.range 10, y^(k+1)/((k:ℝ)+1))+ (Real.log x-Real.log 2) ≤ _ at hp
  dsimp [y] at hp
  linarith only [hp,Real.log_two_lt_d9]

theorem paired_exponent_bounds {j : ℕ} (hj : 4997 ≤ j) (hjt : j ≤ 5222) :
    2 ≤ (pairedExpQ j:ℝ) ∧ (pairedExpQ j:ℝ) ≤ 51/20 := by
  have ha : (4997:ℝ) ≤ j := by exact_mod_cast hj
  have hb : (j:ℝ) ≤ 5222 := by exact_mod_cast hjt
  unfold pairedExpQ
  push_cast
  constructor <;> linarith

theorem paired_floor_comparison {j : ℕ} (hj : 4997 ≤ j) (hjt : j ≤ 5222) :
    (pairedJFloorQ j:ℝ) ≤ firstLayerFloor (pairedExpQ j:ℝ)+
      (315/1000)*(pairWindowQ (pairedExpQ j):ℝ)^2-3/10^6 := by
  let x := (pairedExpQ j:ℝ)
  have hx := paired_exponent_bounds hj hjt
  have hlog := log_paired_upper hx.1 hx.2
  have ht : Real.log x ≤ (pairedLogQ (pairedExpQ j):ℝ) := by
    unfold pairedLogQ
    push_cast
    exact hlog
  have hs : (pairedShapeQ j:ℝ) ≤ x^2-momentShape x := by
    unfold pairedShapeQ momentShape
    push_cast
    change 4*x^2-2*x^2*(pairedLogQ (pairedExpQ j):ℝ)-4*x+1 ≤ _
    linarith only [mul_le_mul_of_nonneg_left ht (sq_nonneg x)]
  have hn : 0 ≤ (pairedShapeQ j:ℝ) := by exact_mod_cast (paired_row_data hj hjt).1
  have hc : (15768337/10^8:ℝ) ≤ coefficient+65/10^6 := by unfold coefficient; linarith only [initial_coefficient.1]
  have hp : 0 ≤ coefficient+65/10^6 := by linarith only [hc]
  have hmul := (mul_le_mul_of_nonneg_right hc hn).trans (mul_le_mul_of_nonneg_left hs hp)
  unfold pairedJFloorQ pairedErrorQ firstLayerFloor
  push_cast
  change (15768337/10^8)*(pairedShapeQ j:ℝ)-(83*x^2+7+(x-1)^2)/10^6+
    (315/1000)*(pairWindowQ (pairedExpQ j):ℝ)^2-3/10^6 ≤ _
  linarith only [hmul]

theorem paired_arithmetic_floor {q j : ℕ} (hq : Real.exp 600000+1 ≤ (q:ℝ))
    (hj : 4997 ≤ j) (hjt : j ≤ 5222) :
    (pairedJFloorQ j:ℝ) ≤ arithmetic q (pairedExpQ j:ℝ) := by
  have hx := paired_exponent_bounds hj hjt
  have hA := arithmetic_pair_floor_high hq (show 1 ≤ (pairedExpQ j:ℝ) by linarith [hx.1])
    (show (pairedExpQ j:ℝ) ≤ 51/20 by linarith [hx.2])
  let X := (pairedExpQ j:ℝ)
  let Y := X/2
  have hX : (12/5:ℝ) ≤ X := by
    have hj' : (4997:ℝ) ≤ j := by exact_mod_cast hj
    unfold X pairedExpQ
    push_cast
    linarith
  have hY : 1 ≤ Y := by dsimp [Y]; linarith
  have hbEq : (pairWindowQ (pairedExpQ j):ℝ) = (80/91)*(Y-1)^2-(6/10^6)*(Y-1) := by
    unfold pairWindowQ Y X
    push_cast
    rfl
  have hb : 0 ≤ (pairWindowQ (pairedExpQ j):ℝ) := by
    rw [hbEq]
    have h : (1/5:ℝ) ≤ Y-1 := by dsimp [Y]; linarith
    nlinarith only [mul_nonneg (show 0 ≤ Y-1 by linarith) (show 0 ≤ (80/91)*(Y-1)-6/10^6 by linarith)]
  have hbm : (pairWindowQ (pairedExpQ j):ℝ) ≤ halfMoment q Y := by
    rw [hbEq]
    have hd : Y+1 ≤ (91/40:ℝ) := by dsimp [Y,X]; linarith only [hx.2]
    have hm := div_le_div_of_nonneg_left (show 0 ≤ 2*(Y-1)^2 by positivity) (show 0 < Y+1 by linarith) hd
    have he : (80/91:ℝ)*(Y-1)^2=2*(Y-1)^2/(91/40) := by ring
    rw [he]
    exact (sub_le_sub_right hm _).trans (half_moment_rational_floor hq hY)
  have hp := pair_gain_high hq hx.1 hx.2 hb hbm
  linarith only [paired_floor_comparison hj hjt,hA,hp]

theorem paired_upper_seed_grid {z : ℝ} (hz : Real.exp 600000+1 ≤ z) {j : ℕ}
    (hj : 4997 ≤ j) (hjt : j ≤ 5222) :
    scaledMain D z (strictSeed z (z^((j:ℝ)/1024))).upper.weights ≤ upper j := by
  let q := ⌈z⌉₊
  let u := (pairedExpQ j:ℝ)
  let level := z^((j:ℝ)/1024)
  have hx := paired_exponent_bounds hj hjt
  have hz6 : Real.exp 6000 ≤ z := by
    have h := Real.exp_le_exp.mpr (show (6000:ℝ)≤600000 by norm_num)
    linarith
  have hz1 : 1 < z := by linarith [Real.add_one_le_exp (6000:ℝ)]
  have hz0 : 0 ≤ z := by linarith
  have hq := hz.trans (Nat.le_ceil z)
  have hm := ceiling_micro_slack_cubic hz6 (show 0 ≤ u by linarith [hx.1]) (show u≤3 by linarith [hx.2])
  have he : u+1/10^6=(j:ℝ)/2048 := by unfold u pairedExpQ; push_cast; ring
  rw [he] at hm
  have hs : z^((j:ℝ)/2048) ≤ Real.sqrt level := by
    apply (Real.le_sqrt (Real.rpow_nonneg hz0 _) (Real.rpow_nonneg hz0 _)).mpr
    rw [← Real.rpow_natCast,← Real.rpow_mul hz0]
    rw [show (j:ℝ)/2048*(2:ℕ)=(j:ℝ)/1024 by push_cast; ring]
  have hx' : 1 < Real.sqrt level := (Real.one_lt_rpow hz1 (show (0:ℝ)<(j:ℝ)/2048 by
    have h : (4997:ℝ) ≤ j := by exact_mod_cast hj
    linarith)).trans_le hs
  have hJ := paired_arithmetic_floor hq hj hjt
  have hdata := paired_row_data hj hjt
  have hpos : 0 < arithmetic q u := (show 0 < (pairedJFloorQ j:ℝ) by exact_mod_cast hdata.2.1).trans_le hJ
  have h := strict_seed_normalized_le hx' (hm.trans_le hs) hpos
  rw [strict_primes_ceiling,sieveV_ceiling] at h
  have hf : (strictSeed z level).upper.main =
      1/selbergG2 (strictSievePrimes z) (Real.sqrt level) := by
    unfold strictSeed
    simp only [Pass124.reindex,seed_upper_formula,Finset.sort_toFinset,if_pos hx']
  have hb : (D:ℝ)*(1/arithmetic q u) ≤ (upper j:ℝ) := by
    rw [← div_eq_mul_one_div]
    apply (div_le_iff₀ hpos).mpr
    have hd : (D:ℝ) ≤ (upper j:ℝ)*(pairedJFloorQ j:ℝ) := by exact_mod_cast hdata.2.2
    exact hd.trans (mul_le_mul_of_nonneg_left hJ (Nat.cast_nonneg _))
  change scaledMain D z (strictSeed z level).upper.weights ≤ upper j
  unfold scaledMain
  rw [strictSeed_upper_exact,hf]
  push_cast
  exact (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg D)).trans hb

end
end TwinJacobsthal.Pass136
