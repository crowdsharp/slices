import Goldbach.RationalLog

/-! Outward rational and interval logarithm wrappers at the verifier's
actual scales. These models cover all positive inputs, with no upper cutoff. -/
namespace Goldbach
namespace Logarithm
open FixedPoint

def lnInterval (I : Interval) : Interval :=
  rescaleDown ⟨(lnRatHiInt I.lo (10^15)).lo,(lnRatHiInt I.hi (10^15)).hi⟩ (10^9)

theorem contained_pos {s : ℤ} (hs : 0 < s) {I : Interval} {x : ℝ}
    (hlo : 0 < I.lo) (hx : Contains s I x) : 0 < x := by
  have hsR : (0 : ℝ) < s := by exact_mod_cast hs
  have hloR : (0 : ℝ) < I.lo := by exact_mod_cast hlo
  nlinarith [hx.1]

/-- Exactly the source's ln_iv assertion, plus the meaning of its input interval. -/
theorem lnInterval_sound {I : Interval} {x : ℝ} (hlo : 0 < I.lo)
    (hx : Contains (10^15) I x) :
    Contains (10^15) (lnInterval I) (Real.log x) := by
  have hs : (0 : ℤ) < 10^15 := by norm_num
  have hhi : 0 < I.hi := hlo.trans_le (contains_ordered hx)
  have hl := lnRatHiInt_sound hlo hs
  have hu := lnRatHiInt_sound hhi hs
  have hb := contains_bounds hs hx
  have hxpos := contained_pos hs hlo hx
  have hlpos : (0 : ℝ) < (I.lo : ℝ)/((10^15 : ℤ) : ℝ) := by
    exact div_pos (by exact_mod_cast hlo) (by positivity)
  have hloglo := Real.log_le_log hlpos hb.1
  have hloghi := Real.log_le_log hxpos hb.2
  have hsH : (0 : ℝ) ≤ ((10^24 : ℤ) : ℝ) := by positivity
  have hh : Contains (10^24)
      ⟨(lnRatHiInt I.lo (10^15)).lo,(lnRatHiInt I.hi (10^15)).hi⟩ (Real.log x) :=
    ⟨hl.1.trans (mul_le_mul_of_nonneg_left hloglo hsH),
      (mul_le_mul_of_nonneg_left hloghi hsH).trans hu.2⟩
  apply rescaleDown_sound (by norm_num : (0 : ℤ) < 10^9)
  convert hh using 1

theorem lnRatHi_ordered {num den : ℕ} (hn : 0 < num) (hd : 0 < den) :
    (lnRatHi num den).lo ≤ (lnRatHi num den).hi :=
  contains_ordered (lnRatHi_sound hn hd)

theorem lnRat_ordered {num den : ℕ} (hn : 0 < num) (hd : 0 < den) :
    (lnRat num den).lo ≤ (lnRat num den).hi :=
  contains_ordered (lnRat_sound hn hd)

/-- Valid input intervals yield valid output intervals for the IVal constructor. -/
theorem lnInterval_ordered {I : Interval} (hlo : 0 < I.lo) (hord : I.lo ≤ I.hi) :
    (lnInterval I).lo ≤ (lnInterval I).hi := by
  have hsR : ((10^15 : ℤ) : ℝ) ≠ 0 := by norm_num
  have hx : Contains (10^15) I ((I.lo : ℝ)/((10^15 : ℤ) : ℝ)) := by
    simp only [Contains, mul_div_cancel₀ _ hsR, le_refl, true_and]
    exact_mod_cast hord
  exact contains_ordered (lnInterval_sound hlo hx)

/-- Mathematical value returned by ln_int_iv before or after a valid cache hit. -/
def lnInteger (n : ℕ) : Interval := lnRat n 1

theorem lnInteger_sound {n : ℕ} (hn : 0 < n) :
    Contains (10^15) (lnInteger n) (Real.log (n : ℝ)) := by
  simpa only [lnInteger, Nat.cast_one, div_one] using lnRat_sound hn (by norm_num : 0 < (1 : ℕ))

def logTen : Interval := lnRat 10 1

theorem logTen_sound : Contains (10^15) logTen (Real.log 10) := by
  simpa only [logTen, Nat.cast_ofNat, Nat.cast_one, div_one] using
    lnRat_sound (by norm_num : 0 < (10 : ℕ)) (by norm_num : 0 < (1 : ℕ))

end Logarithm
end Goldbach
