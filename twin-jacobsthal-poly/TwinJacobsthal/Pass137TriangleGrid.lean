import TwinJacobsthal.Pass137TriangleGridData

namespace TwinJacobsthal.Pass137
open Goldbach.ArithmeticSupports Pass103 Pass104 Pass105 Pass107 Pass128 Pass129 Pass136 Pass102.DPMesh
noncomputable section
set_option maxHeartbeats 4000000

theorem log_triangle_upper {x : ℝ} (hx : 2 ≤ x) (ht : x ≤ 27/10) :
    Real.log x ≤ (6931491808/10^10) - ∑ k ∈ Finset.range 12, (1-x/2)^(k+1)/((k:ℝ)+1) := by
  let y := 1-x/2
  have hy : |y| ≤ 7/20 := by
    apply abs_le.mpr
    dsimp [y]
    constructor <;> linarith
  have ht1 : |y| < 1 := hy.trans_lt (by norm_num)
  have h := (abs_le.mp (Real.abs_log_sub_add_sum_range_le ht1 12)).2
  have hr : |y|^(12+1)/(1-|y|) ≤ 2/10^6 :=
    (div_le_div₀ (by positivity) (pow_le_pow_left₀ (abs_nonneg _) hy _) (by linarith)
      (show 1-(7/20:ℝ) ≤ 1-|y| by linarith)).trans (by norm_num)
  have hp := h.trans hr
  rw [show 1-y=x/2 by dsimp [y]; ring,Real.log_div (by linarith : x≠0) (by norm_num)] at hp
  change (∑ k ∈ Finset.range 12, y^(k+1)/((k:ℝ)+1))+ (Real.log x-Real.log 2) ≤ _ at hp
  dsimp [y] at hp
  linarith only [hp,Real.log_two_lt_d9]

theorem triangle_exponent_bounds {j : ℕ} (hj : 5223 ≤ j) (hjt : j ≤ 5489) :
    2 ≤ (pairedExpQ j:ℝ) ∧ (pairedExpQ j:ℝ) ≤ 27/10 := by
  have ha : (5223:ℝ) ≤ j := by exact_mod_cast hj
  have hb : (j:ℝ) ≤ 5489 := by exact_mod_cast hjt
  unfold pairedExpQ
  push_cast
  constructor <;> linarith

theorem triangle_arithmetic_floor {q j : ℕ} (hq : Real.exp 600000+1 ≤ (q:ℝ))
    (hj : 5223 ≤ j) (hjt : j ≤ 5489) :
    (triangleJFloorQ j:ℝ) ≤ arithmetic q (pairedExpQ j:ℝ) := by
  let x := (pairedExpQ j:ℝ)
  have hx := triangle_exponent_bounds hj hjt
  have hlog : Real.log x ≤ (triangleLogQ (pairedExpQ j):ℝ) := by
    unfold triangleLogQ
    push_cast
    exact log_triangle_upper hx.1 hx.2
  have hs : (triangleShapeQ j:ℝ) ≤ x^2-momentShape x := by
    unfold triangleShapeQ momentShape
    push_cast
    change 4*x^2-2*x^2*(triangleLogQ (pairedExpQ j):ℝ)-4*x+1 ≤ _
    linarith only [mul_le_mul_of_nonneg_left hlog (sq_nonneg x)]
  have hn : 0 ≤ (triangleShapeQ j:ℝ) := by exact_mod_cast (triangle_row_data hj hjt).1
  have hc : (15768337/10^8:ℝ) ≤ coefficient+65/10^6 := by
    unfold coefficient
    linarith only [initial_coefficient.1]
  have hp : 0 ≤ coefficient+65/10^6 := by linarith only [hc]
  have hmul := (mul_le_mul_of_nonneg_right hc hn).trans (mul_le_mul_of_nonneg_left hs hp)
  have hA := arithmetic_pair_floor_log hq (show 1 ≤ x by linarith [hx.1]) (show x ≤ 3 by linarith [hx.2])
  have hP := triangle_pair_floor hq hx.1 (show x ≤ 3 by linarith [hx.2])
  have hG := triangle_gain_cast j
  unfold triangleJFloorQ triangleErrorQ
  push_cast
  change (15768337/10^8)*(triangleShapeQ j:ℝ)-
    (83*x^2+4+(x-1)^2+6*(triangleLogQ (pairedExpQ j):ℝ)+18/10^6)/10^6+
    (triangleGainQ j:ℝ) ≤ _
  unfold logarithmicLayerFloor at hA
  linarith only [hmul,hA,hP,hG,hlog]

theorem triangle_upper_seed_grid {z : ℝ} (hz : Real.exp 600000+1 ≤ z) {j : ℕ}
    (hj : 5223 ≤ j) (hjt : j ≤ 5489) :
    scaledMain D z (strictSeed z (z^((j:ℝ)/1024))).upper.weights ≤ upper j := by
  let q := ⌈z⌉₊
  let u := (pairedExpQ j:ℝ)
  let level := z^((j:ℝ)/1024)
  have hx := triangle_exponent_bounds hj hjt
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
    have h : (5223:ℝ) ≤ j := by exact_mod_cast hj
    linarith)).trans_le hs
  have hJ := triangle_arithmetic_floor hq hj hjt
  have hdata := triangle_row_data hj hjt
  have hpos : 0 < arithmetic q u := (show 0 < (triangleJFloorQ j:ℝ) by exact_mod_cast hdata.2.1).trans_le hJ
  have h := strict_seed_normalized_le hx' (hm.trans_le hs) hpos
  rw [strict_primes_ceiling,sieveV_ceiling] at h
  have hf : (strictSeed z level).upper.main =
      1/selbergG2 (strictSievePrimes z) (Real.sqrt level) := by
    unfold strictSeed
    simp only [Pass124.reindex,seed_upper_formula,Finset.sort_toFinset,if_pos hx']
  have hb : (D:ℝ)*(1/arithmetic q u) ≤ (upper j:ℝ) := by
    rw [← div_eq_mul_one_div]
    apply (div_le_iff₀ hpos).mpr
    have hd : (D:ℝ) ≤ (upper j:ℝ)*(triangleJFloorQ j:ℝ) := by exact_mod_cast hdata.2.2
    exact hd.trans (mul_le_mul_of_nonneg_left hJ (Nat.cast_nonneg _))
  change scaledMain D z (strictSeed z level).upper.weights ≤ upper j
  unfold scaledMain
  rw [strictSeed_upper_exact,hf]
  push_cast
  exact (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg D)).trans hb

end
end TwinJacobsthal.Pass137
