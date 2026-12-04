import Goldbach.LogReduction

/-! Logarithmic reconstruction and the exact high-scale rational evaluator. -/
namespace Goldbach
namespace Logarithm
open FixedPoint

noncomputable def reductionLog (r : Reduction) : ℝ :=
  (r.shift : ℝ)*Real.log 2 + Real.log ((r.num : ℝ)/(r.den : ℝ))

theorem initialReduction_log {num den : ℕ} (hn : 0 < num) (hd : 0 < den) :
    reductionLog (initialReduction num den) = Real.log ((num : ℝ)/(den : ℝ)) := by
  have hnR : (num : ℝ) ≠ 0 := by exact_mod_cast ne_of_gt hn
  have hdR : (den : ℝ) ≠ 0 := by exact_mod_cast ne_of_gt hd
  unfold initialReduction
  split_ifs with h
  · simp only [reductionLog, size_difference_nonneg h, Int.cast_natCast,
      Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    rw [Real.log_div hnR (mul_ne_zero hdR (by positivity)),
      Real.log_mul hdR (by positivity), Real.log_pow, Real.log_div hnR hdR]
    ring
  · simp only [reductionLog, size_difference_neg h, Int.cast_neg, Int.cast_natCast,
      Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    rw [Real.log_div (mul_ne_zero hnR (by positivity)) hdR,
      Real.log_mul hnR (by positivity), Real.log_pow, Real.log_div hnR hdR]
    ring

theorem correctReduction_log {r : Reduction} (hn : 0 < r.num) (hd : 0 < r.den) :
    reductionLog (correctReduction r) = reductionLog r := by
  have hnR : (r.num : ℝ) ≠ 0 := by exact_mod_cast ne_of_gt hn
  have hdR : (r.den : ℝ) ≠ 0 := by exact_mod_cast ne_of_gt hd
  unfold correctReduction
  split_ifs
  · simp only [reductionLog, Nat.cast_mul, Nat.cast_ofNat, Int.cast_sub, Int.cast_one]
    rw [Real.log_div (mul_ne_zero (by norm_num) hnR) hdR,
      Real.log_mul (by norm_num) hnR, Real.log_div hnR hdR]
    ring
  · simp only [reductionLog, Nat.cast_mul, Nat.cast_ofNat, Int.cast_add, Int.cast_one]
    rw [Real.log_div hnR (mul_ne_zero (by norm_num) hdR),
      Real.log_mul (by norm_num) hdR, Real.log_div hnR hdR]
    ring
  · rfl

theorem reduceRatio_log {num den : ℕ} (hn : 0 < num) (hd : 0 < den) :
    reductionLog (reduceRatio num den) = Real.log ((num : ℝ)/(den : ℝ)) := by
  rw [reduceRatio, correctReduction_log (initialReduction_positive hn hd).1
    (initialReduction_positive hn hd).2]
  exact initialReduction_log hn hd

/-- Functional model of ln_rat_hi using the source's actual high scale. -/
def lnRatHi (num den : ℕ) : Interval :=
  let r := reduceRatio num den
  add (scaleInt logTwo r.shift) (atanhEval (10^24) r.num r.den)

theorem lnRatHi_sound {num den : ℕ} (hn : 0 < num) (hd : 0 < den) :
    Contains (10^24) (lnRatHi num den) (Real.log ((num : ℝ)/(den : ℝ))) := by
  have hdom := reduceRatio_domain hn hd
  have hr := atanhEval_sound (by norm_num : (0 : ℤ) < 10^24)
    (by exact_mod_cast hdom.2.1 : (0 : ℤ) < (reduceRatio num den).den)
    (by exact_mod_cast hdom.2.2.1 : ((reduceRatio num den).den : ℤ) ≤ 2*(reduceRatio num den).num)
    (by exact_mod_cast hdom.2.2.2 : ((reduceRatio num den).num : ℤ) ≤ 2*(reduceRatio num den).den)
  have hh := add_sound (scaleInt_sound logTwo_sound (reduceRatio num den).shift) hr
  simp only [Int.cast_natCast] at hh
  change Contains (10^24) (lnRatHi num den) (reductionLog (reduceRatio num den)) at hh
  rwa [reduceRatio_log hn hd] at hh

/-- Low-scale outward conversion in ln_rat_iv. -/
def lnRat (num den : ℕ) : Interval := rescaleDown (lnRatHi num den) (10^9)

theorem lnRat_sound {num den : ℕ} (hn : 0 < num) (hd : 0 < den) :
    Contains (10^15) (lnRat num den) (Real.log ((num : ℝ)/(den : ℝ))) := by
  apply rescaleDown_sound (by norm_num : (0 : ℤ) < 10^9)
  convert lnRatHi_sound hn hd using 1

/-- Positive Python integer inputs are embedded without changing their value. -/
def lnRatHiInt (num den : ℤ) : Interval := lnRatHi num.toNat den.toNat

theorem lnRatHiInt_sound {num den : ℤ} (hn : 0 < num) (hd : 0 < den) :
    Contains (10^24) (lnRatHiInt num den) (Real.log ((num : ℝ)/(den : ℝ))) := by
  have hnn : 0 < num.toNat := by omega
  have hdn : 0 < den.toNat := by omega
  have hh := lnRatHi_sound hnn hdn
  have heN : (num.toNat : ℝ) = (num : ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg hn.le
  have heD : (den.toNat : ℝ) = (den : ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg hd.le
  simpa only [lnRatHiInt, heN, heD] using hh

def lnRatInt (num den : ℤ) : Interval := rescaleDown (lnRatHiInt num den) (10^9)

theorem lnRatInt_sound {num den : ℤ} (hn : 0 < num) (hd : 0 < den) :
    Contains (10^15) (lnRatInt num den) (Real.log ((num : ℝ)/(den : ℝ))) := by
  apply rescaleDown_sound (by norm_num : (0 : ℤ) < 10^9)
  convert lnRatHiInt_sound hn hd using 1

end Logarithm
end Goldbach
