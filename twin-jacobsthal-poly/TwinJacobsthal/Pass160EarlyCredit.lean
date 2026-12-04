import TwinJacobsthal.Pass158Residual
import TwinJacobsthal.Pass141ShortWeights

namespace TwinJacobsthal.Pass160
open Goldbach.ArithmeticSupports Pass103 Pass107 Pass124 Pass126 Pass127 Pass128 Pass129
open Pass136 Pass137 Pass139 Pass141 Pass102.DPMesh
noncomputable section
set_option maxHeartbeats 5000000
set_option maxRecDepth 12000

def creditSlab (r : ℕ) : ℕ :=
  ([5121,5400,5600,5800,6000,6200,6350] : List ℕ)[r]?.getD 6350

def creditAt (k : ℕ) : ℕ :=
  if k < 5121 then 0 else if k < 5400 then 2200000000 else
  if k < 5600 then 1920000000 else if k < 5800 then 1600000000 else
  if k < 6000 then 1240000000 else if k < 6200 then 820000000 else
  if k < 6350 then 460000000 else 0

theorem credit_slab_const {r k : ℕ} (hr : r < 6)
    (hl : creditSlab r ≤ k) (hu : k < creditSlab (r+1)) :
    creditAt k = creditAt (creditSlab r) := by
  interval_cases r <;> norm_num [creditSlab] at hl hu ⊢ <;> simp only [creditAt] <;> split_ifs <;> omega

theorem credit_outside {k : ℕ} (hk : k < 5121 ∨ 6350 ≤ k) : creditAt k = 0 := by
  rcases hk with hk | hk
  · simp [creditAt, hk]
  · simp only [creditAt, if_neg (show ¬ k < 5121 by omega),
      if_neg (show ¬ k < 5400 by omega),if_neg (show ¬ k < 5600 by omega),
      if_neg (show ¬ k < 5800 by omega),if_neg (show ¬ k < 6000 by omega),
      if_neg (show ¬ k < 6200 by omega),if_neg (show ¬ k < 6350 by omega)]

/-- Retain the certified arithmetic floor when comparing the actual
Selberg seed with a selected numerical ceiling. -/
theorem triangle_seed_ceiling {z : ℝ} (hz : Real.exp 600000+1 ≤ z) {j : ℕ}
    (hj : 4097 ≤ j) (ht : j ≤ 5489) {bound : ℕ}
    (hb : (D:ℚ) ≤ (bound:ℚ)*shortTriangleFloorQ j) :
    scaledMain D z (strictSeed z (earlyShortLevel z j)).upper.weights ≤ bound := by
  let q := ⌈z⌉₊
  let u := (shortExpQ j:ℝ)
  let level := earlyShortLevel z j
  have hz6 : Real.exp 6000 ≤ z :=
    (Real.exp_le_exp.mpr (by norm_num : (6000:ℝ)≤600000)).trans (by linarith only [hz])
  have hz1 : 1 < z := by linarith [Real.add_one_le_exp (6000:ℝ)]
  have hz0 : 0 ≤ z := by linarith
  have hq := hz.trans (Nat.le_ceil z)
  have hx : 2 ≤ u ∧ u ≤ 27/10 := short_triangle_exponent_bounds hj ht
  have hm := ceiling_micro_slack_cubic hz6 (show 0 ≤ u by linarith only [hx.1])
    (show u ≤ 3 by linarith only [hx.2])
  have hs : z^(u+1/10^6) ≤ Real.sqrt level := by
    apply (Real.le_sqrt (Real.rpow_nonneg hz0 _) (Real.rpow_nonneg hz0 _)).mpr
    rw [← Real.rpow_natCast,← Real.rpow_mul hz0]
    have he : (u+1/10^6)*(2:ℕ)=(j:ℝ)/1024-98/10^6 := by unfold u shortExpQ; push_cast; ring
    rw [he]
  have hX : 1 < Real.sqrt level := (Real.one_lt_rpow hz1 (by linarith only [hx.1])).trans_le hs
  have hf : 0 < (shortTriangleFloorQ j:ℝ) := by exact_mod_cast (short_triangle_row_data hj ht).2.1
  have hfloor : (shortTriangleFloorQ j:ℝ) ≤ arithmetic q u :=
    short_triangle_arithmetic_floor hq hj ht
  have hA : 0 < arithmetic q u := hf.trans_le hfloor
  have h := strict_seed_normalized_le hX (hm.trans_le hs) hA
  rw [strict_primes_ceiling,sieveV_ceiling] at h
  have heq : (strictSeed z level).upper.main =
      1/selbergG2 (strictSievePrimes z) (Real.sqrt level) := by
    unfold strictSeed
    simp only [Pass124.reindex,seed_upper_formula,Finset.sort_toFinset,if_pos hX]
  have hB : (D:ℝ)*(1/arithmetic q u) ≤ (bound:ℝ) := by
    rw [← div_eq_mul_one_div]
    apply (div_le_iff₀ hA).mpr
    have hbR : (D:ℝ) ≤ (bound:ℝ)*(shortTriangleFloorQ j:ℝ) := by exact_mod_cast hb
    exact hbR.trans (mul_le_mul_of_nonneg_left hfloor (Nat.cast_nonneg bound))
  change scaledMain D z (strictSeed z level).upper.weights ≤ bound
  unfold scaledMain
  rw [strictSeed_upper_exact,heq]
  push_cast
  exact (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg D)).trans hB

end
end TwinJacobsthal.Pass160
