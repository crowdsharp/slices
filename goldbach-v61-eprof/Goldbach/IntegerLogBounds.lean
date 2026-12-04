import Goldbach.LogEndpointBounds

/-! Coarse, uniform bounds on computed logarithms for all relevant integers.
No table enumeration or external numeric certificate is used. -/
namespace Goldbach
namespace Logarithm
open FixedPoint

theorem initialReduction_integer {n : ℕ} (hn : 0 < n) :
    initialReduction n 1 = ⟨n,2^(n.size-1),(n.size : ℤ)-1⟩ := by
  have hs := Nat.size_pos.mpr hn
  simp only [initialReduction,show (1 : ℕ).size = 1 by simp]
  rw [if_pos (by omega)]
  simp

theorem reduceRatio_integer_shift {n : ℕ} (hn : 0 < n) :
    (n.size : ℤ)-1 ≤ (reduceRatio n 1).shift ∧ (reduceRatio n 1).shift ≤ (n.size : ℤ) := by
  have hs := Nat.size_pos.mpr hn
  have hp : 2^(n.size-1) ≤ n := Nat.lt_size.mp (by omega)
  have hf : ¬3*n < 2*2^(n.size-1) := by omega
  rw [reduceRatio,initialReduction_integer hn]
  simp only [correctReduction,if_neg hf]
  split_ifs <;> simp only <;> omega

theorem integer_shift_range {n : ℕ} (h5 : 5 ≤ n) (h20 : n ≤ 20000) :
    2 ≤ (reduceRatio n 1).shift ∧ (reduceRatio n 1).shift ≤ 15 := by
  have hlow : 2 < n.size := Nat.lt_size.mpr (by norm_num; omega)
  have hupp : n.size ≤ 15 := Nat.size_le.mpr (by norm_num; omega)
  have hshift := reduceRatio_integer_shift (show 0 < n by omega)
  omega

theorem integer_shift_ge_eight {n : ℕ} (h293 : 293 ≤ n) :
    8 ≤ (reduceRatio n 1).shift := by
  have hlow : 8 < n.size := Nat.lt_size.mpr (by norm_num; omega)
  have hshift := reduceRatio_integer_shift (show 0 < n by omega)
  omega

theorem lnRatHi_integer_bounds {n : ℕ} (h5 : 5 ≤ n) (h20 : n ≤ 20000) :
    0 ≤ (lnRatHi n 1).lo ∧ (lnRatHi n 1).hi ≤ 12*10^24 := by
  have hm := integer_shift_range h5 h20
  have hdom := reduceRatio_domain (show 0 < n by omega) (by norm_num : 0 < (1 : ℕ))
  have hb := atanhEval_endpoint_bounds
    (by exact_mod_cast hdom.2.1 : (0 : ℤ) < (reduceRatio n 1).den)
    (by exact_mod_cast hdom.2.2.1 : ((reduceRatio n 1).den : ℤ) ≤ 2*(reduceRatio n 1).num)
    (by exact_mod_cast hdom.2.2.2 : ((reduceRatio n 1).num : ℤ) ≤ 2*(reduceRatio n 1).den)
  have hm0 : 0 ≤ (reduceRatio n 1).shift := by omega
  simp only [lnRatHi,add,scaleInt,if_pos hm0]
  rw [logTwo_eq] at hb ⊢
  norm_num only [Int.reducePow] at hb ⊢
  constructor <;> omega

theorem lnRatHi_integer_lo_large {n : ℕ} (h293 : 293 ≤ n) :
    4*10^24 ≤ (lnRatHi n 1).lo := by
  have hm := integer_shift_ge_eight h293
  have hdom := reduceRatio_domain (show 0 < n by omega) (by norm_num : 0 < (1 : ℕ))
  have hb := atanhEval_endpoint_bounds
    (by exact_mod_cast hdom.2.1 : (0 : ℤ) < (reduceRatio n 1).den)
    (by exact_mod_cast hdom.2.2.1 : ((reduceRatio n 1).den : ℤ) ≤ 2*(reduceRatio n 1).num)
    (by exact_mod_cast hdom.2.2.2 : ((reduceRatio n 1).num : ℤ) ≤ 2*(reduceRatio n 1).den)
  have hm0 : 0 ≤ (reduceRatio n 1).shift := by omega
  simp only [lnRatHi,add,scaleInt,if_pos hm0]
  rw [logTwo_eq] at hb ⊢
  norm_num only [Int.reducePow] at hb ⊢
  omega

theorem lnInteger_bounds_small {n : ℕ} (h5 : 5 ≤ n) (h20 : n ≤ 20000) :
    0 ≤ (lnInteger n).lo ∧ (lnInteger n).hi ≤ 12*10^15 := by
  have hh := lnRatHi_integer_bounds h5 h20
  change 0 ≤ (lnRatHi n 1).lo/(10^9) ∧ ceilDiv (lnRatHi n 1).hi (10^9) ≤ 12*10^15
  constructor
  · exact Int.ediv_nonneg hh.1 (by norm_num)
  · apply (ceilDiv_le_iff_mul (by norm_num : (0 : ℤ) < 10^9)).mpr
    convert hh.2 using 1

theorem lnInteger_lo_ge_four {n : ℕ} (h293 : 293 ≤ n) :
    4*10^15 ≤ (lnInteger n).lo := by
  change 4*10^15 ≤ (lnRatHi n 1).lo/(10^9)
  apply (Int.le_ediv_iff_mul_le (by norm_num : (0 : ℤ) < 10^9)).mpr
  convert lnRatHi_integer_lo_large h293 using 1

end Logarithm
end Goldbach
