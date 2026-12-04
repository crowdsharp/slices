import Goldbach.GridIndexCapacity
import Goldbach.IntegerLogBounds
import Goldbach.J0GridLogCertificates

/-! Computed prime shifts for the manuscript grid. Positivity is uniform
for every integer at least five, without an enumerated upper bound. -/
set_option Elab.async false
namespace Goldbach
namespace LogGridDP
open FixedPoint Logarithm

def paperGrid : Grid := ⟨10^15,3,500,by norm_num,by norm_num,by norm_num⟩
def primeLow (p : ℕ) : ℕ := lowerIndex paperGrid (lnInteger p)
def primeHigh (p : ℕ) : ℕ := upperIndex paperGrid (lnInteger p)

theorem paper_delta : delta paperGrid = (3 : ℝ)/500 := by rfl

theorem integer_shift_ge_two {n : ℕ} (h5 : 5 ≤ n) :
    2 ≤ (reduceRatio n 1).shift := by
  have hlow : 2 < n.size := Nat.lt_size.mpr (by norm_num; omega)
  have hshift := reduceRatio_integer_shift (show 0 < n by omega)
  omega

theorem lnRatHi_lo_ge_half {n : ℕ} (h5 : 5 ≤ n) :
    500000000000000000000000 ≤ (lnRatHi n 1).lo := by
  have hm := integer_shift_ge_two h5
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

theorem lnInteger_lo_ge_half {n : ℕ} (h5 : 5 ≤ n) :
    500000000000000 ≤ (lnInteger n).lo := by
  change 500000000000000 ≤ (lnRatHi n 1).lo/(10^9)
  apply (Int.le_ediv_iff_mul_le (by norm_num : (0 : ℤ) < 10^9)).mpr
  convert lnRatHi_lo_ge_half h5 using 1

theorem primeLow_pos {p : ℕ} (hp : 5 ≤ p) : 1 ≤ primeLow p := by
  apply lowerIndex_ge_one
  have h := lnInteger_lo_ge_half hp
  change (3 : ℤ)*10^15 ≤ (lnInteger p).lo*500
  norm_num only [Int.reducePow]
  omega

theorem primeLow_sound {p : ℕ} (hp : 1 ≤ p) :
    delta paperGrid*(primeLow p : ℝ) ≤ Real.log (p : ℝ) :=
  lowerIndex_sound paperGrid (lnInteger_sound (by omega))
    (Real.log_nonneg (by exact_mod_cast hp))

theorem primeHigh_sound {p : ℕ} (hp : 0 < p) :
    Real.log (p : ℝ) ≤ delta paperGrid*(primeHigh p : ℝ) :=
  upperIndex_sound paperGrid (lnInteger_sound hp)

theorem prime_indices_ordered {p : ℕ} (hp : 1 ≤ p) : primeLow p ≤ primeHigh p :=
  indices_ordered paperGrid (lnInteger_sound (by omega))
    (Real.log_nonneg (by exact_mod_cast hp))

theorem primeHigh_pos {p : ℕ} (hp : 5 ≤ p) : 1 ≤ primeHigh p :=
  (primeLow_pos hp).trans (prime_indices_ordered (by omega))

theorem five_indices : primeLow 5 = 268 ∧ primeHigh 5 = 269 := by
  simp only [primeLow,primeHigh,lowerIndex,upperIndex,J0Grid.log5_interval,paperGrid]
  decide +kernel

theorem seven_indices : primeLow 7 = 324 ∧ primeHigh 7 = 325 := by
  simp only [primeLow,primeHigh,lowerIndex,upperIndex,J0Grid.log7_interval,paperGrid]
  decide +kernel

theorem paper_grid_guard :
    0 < paperGrid.num*paperGrid.scale ∧
    paperGrid.num*paperGrid.scale ≤ ((lnInteger 5).lo/2)*paperGrid.den := by
  rw [J0Grid.log5_interval]
  decide +kernel

end LogGridDP
end Goldbach
