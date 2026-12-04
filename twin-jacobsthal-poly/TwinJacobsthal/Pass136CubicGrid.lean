import TwinJacobsthal.Pass136HighLayers
import TwinJacobsthal.Pass136CubicGridData
import TwinJacobsthal.Pass134MiddleBand
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

namespace TwinJacobsthal.Pass136
open Goldbach.ArithmeticSupports Pass103 Pass104 Pass105 Pass107 Pass128 Pass129 Pass102.DPMesh
noncomputable section
set_option maxHeartbeats 4000000

theorem log_cubic_upper {x : ℝ} (hx : 2 ≤ x) (ht : x ≤ 49/20) :
    Real.log x ≤ (6931491808/10^10) - ∑ k ∈ Finset.range 8, (1-x/2)^(k+1)/((k:ℝ)+1) := by
  let y := 1-x/2
  have hy : |y| ≤ 9/40 := by
    apply abs_le.mpr
    dsimp [y]
    constructor <;> linarith
  have ht1 : |y| < 1 := hy.trans_lt (by norm_num)
  have h := (abs_le.mp (Real.abs_log_sub_add_sum_range_le ht1 8)).2
  have hr : |y|^(8+1)/(1-|y|) ≤ 2/10^6 :=
    (div_le_div₀ (by positivity) (pow_le_pow_left₀ (abs_nonneg _) hy _) (by linarith)
      (show 1-(9/40:ℝ) ≤ 1-|y| by linarith)).trans (by norm_num)
  have hp := h.trans hr
  rw [show 1-y=x/2 by dsimp [y]; ring,Real.log_div (by linarith : x≠0) (by norm_num)] at hp
  change (∑ k ∈ Finset.range 8, y^(k+1)/((k:ℝ)+1))+ (Real.log x-Real.log 2) ≤ _ at hp
  dsimp [y] at hp
  linarith only [hp,Real.log_two_lt_d9]

theorem cubic_exponent_bounds {j : ℕ} (hj : 4097 ≤ j) (hjt : j ≤ 4996) :
    2 ≤ (cubicExpQ j:ℝ) ∧ (cubicExpQ j:ℝ) ≤ 49/20 := by
  have ha : (4097:ℝ) ≤ j := by exact_mod_cast hj
  have hb : (j:ℝ) ≤ 4996 := by exact_mod_cast hjt
  unfold cubicExpQ
  push_cast
  constructor <;> linarith

theorem cubic_floor_comparison {j : ℕ} (hj : 4097 ≤ j) (hjt : j ≤ 4996) :
    (cubicJFloorQ j:ℝ) ≤ firstLayerFloor (cubicExpQ j:ℝ) := by
  let x := (cubicExpQ j:ℝ)
  have hx := cubic_exponent_bounds hj hjt
  have hlog := log_cubic_upper hx.1 hx.2
  have ht : Real.log x ≤ (cubicLogQ (cubicExpQ j):ℝ) := by
    unfold cubicLogQ
    push_cast
    exact hlog
  have hs : (cubicShapeQ j:ℝ) ≤ x^2-momentShape x := by
    unfold cubicShapeQ momentShape
    push_cast
    change 4*x^2-2*x^2*(cubicLogQ (cubicExpQ j):ℝ)-4*x+1 ≤ _
    linarith only [mul_le_mul_of_nonneg_left ht (sq_nonneg x)]
  have hn : 0 ≤ (cubicShapeQ j:ℝ) := by exact_mod_cast (cubic_row_data hj hjt).1
  have hc : (15768337/10^8:ℝ) ≤ coefficient+65/10^6 := by unfold coefficient; linarith only [initial_coefficient.1]
  have hp : 0 ≤ coefficient+65/10^6 := by linarith only [hc]
  have hmul := (mul_le_mul_of_nonneg_right hc hn).trans (mul_le_mul_of_nonneg_left hs hp)
  unfold cubicJFloorQ cubicErrorQ firstLayerFloor
  push_cast
  change (15768337/10^8)*(cubicShapeQ j:ℝ)-(83*x^2+7+(x-1)^2)/10^6 ≤ _
  linarith only [hmul]

theorem cubic_arithmetic_floor {q j : ℕ} (hq : Real.exp 600000+1 ≤ (q:ℝ))
    (hj : 4097 ≤ j) (hjt : j ≤ 4996) :
    (cubicJFloorQ j:ℝ) ≤ arithmetic q (cubicExpQ j:ℝ) := by
  have hx := cubic_exponent_bounds hj hjt
  have hA := arithmetic_pair_floor_high hq (show 1 ≤ (cubicExpQ j:ℝ) by linarith [hx.1])
    (show (cubicExpQ j:ℝ) ≤ 51/20 by linarith [hx.2])
  have hp := pair_layer_nonnegative hq (Real.rpow_nonneg (Nat.cast_nonneg q) (cubicExpQ j:ℝ))
  linarith only [cubic_floor_comparison hj hjt,hA,hp]

theorem ceiling_micro_slack_cubic {z u : ℝ} (hz : Real.exp 6000 ≤ z) (hu : 0 ≤ u) (hut : u ≤ 3) :
    (⌈z⌉₊:ℝ)^u < z^(u+1/10^6) := by
  have hz0 : 0 < z := (Real.exp_pos _).trans_le hz
  have hq : 0 < (⌈z⌉₊:ℝ) := hz0.trans_le (Nat.le_ceil z)
  have hz6 : (6000:ℝ) ≤ z := by linarith [Real.add_one_le_exp (6000:ℝ)]
  have hlog : 6000 ≤ Real.log z := by simpa using Real.log_le_log (Real.exp_pos 6000) hz
  have hceil := Nat.ceil_lt_add_one hz0.le
  have hd : (⌈z⌉₊:ℝ)/z-1 ≤ 1/6000 := by
    have h := (div_le_iff₀ hz0).mpr (show (⌈z⌉₊:ℝ) ≤ (1+1/6000)*z by linarith)
    linarith only [h]
  have he := Real.log_le_sub_one_of_pos (div_pos hq hz0)
  rw [Real.log_div hq.ne' hz0.ne'] at he
  have hm := mul_le_mul_of_nonneg_right (show Real.log (⌈z⌉₊:ℝ) ≤ Real.log z+1/6000 by linarith) hu
  rw [Real.rpow_def_of_pos hq,Real.rpow_def_of_pos hz0]
  exact Real.exp_lt_exp.mpr (by linarith only [hm,hut,hlog])

theorem cubic_upper_seed_grid {z : ℝ} (hz : Real.exp 600000+1 ≤ z) {j : ℕ}
    (hj : 4097 ≤ j) (hjt : j ≤ 4996) :
    scaledMain D z (strictSeed z (z^((j:ℝ)/1024))).upper.weights ≤ upper j := by
  let q := ⌈z⌉₊
  let u := (cubicExpQ j:ℝ)
  let level := z^((j:ℝ)/1024)
  have hx := cubic_exponent_bounds hj hjt
  have hz6 : Real.exp 6000 ≤ z := by
    have h := Real.exp_le_exp.mpr (show (6000:ℝ)≤600000 by norm_num)
    linarith
  have hz1 : 1 < z := by linarith [Real.add_one_le_exp (6000:ℝ)]
  have hz0 : 0 ≤ z := by linarith
  have hq := hz.trans (Nat.le_ceil z)
  have hm := ceiling_micro_slack_cubic hz6 (show 0 ≤ u by linarith [hx.1]) (show u≤3 by linarith [hx.2])
  have he : u+1/10^6=(j:ℝ)/2048 := by unfold u cubicExpQ; push_cast; ring
  rw [he] at hm
  have hs : z^((j:ℝ)/2048) ≤ Real.sqrt level := by
    apply (Real.le_sqrt (Real.rpow_nonneg hz0 _) (Real.rpow_nonneg hz0 _)).mpr
    rw [← Real.rpow_natCast,← Real.rpow_mul hz0]
    rw [show (j:ℝ)/2048*(2:ℕ)=(j:ℝ)/1024 by push_cast; ring]
  have hx' : 1 < Real.sqrt level := (Real.one_lt_rpow hz1 (show (0:ℝ)<(j:ℝ)/2048 by
    have h : (4097:ℝ) ≤ j := by exact_mod_cast hj
    linarith)).trans_le hs
  have hJ := cubic_arithmetic_floor hq hj hjt
  have hdata := cubic_row_data hj hjt
  have hpos : 0 < arithmetic q u := (show 0 < (cubicJFloorQ j:ℝ) by exact_mod_cast hdata.2.1).trans_le hJ
  have h := strict_seed_normalized_le hx' (hm.trans_le hs) hpos
  rw [strict_primes_ceiling,sieveV_ceiling] at h
  have hf : (strictSeed z level).upper.main =
      1/selbergG2 (strictSievePrimes z) (Real.sqrt level) := by
    unfold strictSeed
    simp only [Pass124.reindex,seed_upper_formula,Finset.sort_toFinset,if_pos hx']
  have hb : (D:ℝ)*(1/arithmetic q u) ≤ (upper j:ℝ) := by
    rw [← div_eq_mul_one_div]
    apply (div_le_iff₀ hpos).mpr
    have hd : (D:ℝ) ≤ (upper j:ℝ)*(cubicJFloorQ j:ℝ) := by exact_mod_cast hdata.2.2
    exact hd.trans (mul_le_mul_of_nonneg_left hJ (Nat.cast_nonneg _))
  change scaledMain D z (strictSeed z level).upper.weights ≤ upper j
  unfold scaledMain
  rw [strictSeed_upper_exact,hf]
  push_cast
  exact (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg D)).trans hb

end
end TwinJacobsthal.Pass136
