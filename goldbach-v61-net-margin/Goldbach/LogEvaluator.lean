import Goldbach.LogSeries

/-! Pure fixed-point model of _atanh_series_hi, including the exact positive
recurrence, remainder padding, reciprocal sign branch and equality shortcut. -/
open scoped BigOperators
namespace Goldbach
namespace Logarithm
open FixedPoint

def oddPower (s a b : ℤ) : ℕ → Interval
  | 0 => rational s a b
  | n+1 => mulCode s (oddPower s a b n) (rational s (a*a) (b*b))

def oddSum (s a b : ℤ) : ℕ → Interval
  | 0 => exact s 0
  | n+1 => add (oddSum s a b n) (divInt (oddPower s a b n) (2*n+1))

def positiveEval (s num den : ℤ) : Interval :=
  let a := num-den
  let b := num+den
  let total := oddSum s a b 26
  let rem := ceilDiv (9*(oddPower s a b 26).hi) 212 + 2
  ⟨2*total.lo, 2*total.hi+rem⟩

def atanhEval (s num den : ℤ) : Interval :=
  if num = den then exact s 0
  else if num < den then neg (positiveEval s den num)
  else positiveEval s num den

theorem oddPower_sound {s : ℤ} (hs : 0 < s) (a : ℤ) {b : ℤ} (hb : 0 < b) (n : ℕ) :
    Contains s (oddPower s a b n) (((a : ℝ)/(b : ℝ))^(2*n+1)) := by
  induction n with
  | zero => simpa [oddPower] using rational_sound s a hb
  | succ n ih =>
    have hsq := rational_sound s (a*a) (mul_pos hb hb)
    have he : ((a*a : ℤ) : ℝ)/((b*b : ℤ) : ℝ) = ((a : ℝ)/(b : ℝ))^2 := by
      push_cast
      ring
    rw [he] at hsq
    have hh := mulCode_sound hs ih hsq
    rw [oddPower]
    convert hh using 1
    rw [← pow_add]
    congr 1

/-- Every power lower endpoint is nonnegative on the positive branch. -/
theorem oddPower_lo_nonneg {s a b : ℤ} (hs : 0 < s) (ha : 0 ≤ a) (hb : 0 < b)
    (n : ℕ) : 0 ≤ (oddPower s a b n).lo := by
  have hy : 0 ≤ (rational s (a*a) (b*b)).lo := by
    change 0 ≤ (s*(a*a))/(b*b)
    exact Int.ediv_nonneg (by positivity) (by positivity)
  induction n with
  | zero =>
    change 0 ≤ s*a/b
    exact Int.ediv_nonneg (mul_nonneg hs.le ha) hb.le
  | succ n ih =>
    simp only [oddPower, mulCode, if_pos (And.intro ih hy)]
    exact Int.ediv_nonneg (mul_nonneg ih hy) hs.le

/-- On the asserted branch the model is exactly the two endpoint
multiplications in the source, with one outward rounding per endpoint. -/
theorem oddPower_step_eq {s a b : ℤ} (hs : 0 < s) (ha : 0 ≤ a) (hb : 0 < b)
    (n : ℕ) : oddPower s a b (n+1) =
      ⟨(oddPower s a b n).lo*(rational s (a*a) (b*b)).lo/s,
       ceilDiv ((oddPower s a b n).hi*(rational s (a*a) (b*b)).hi) s⟩ := by
  have hy : 0 ≤ (rational s (a*a) (b*b)).lo :=
    Int.ediv_nonneg (by positivity) (by positivity)
  simp only [oddPower, mulCode, if_pos (And.intro (oddPower_lo_nonneg hs ha hb n) hy)]

theorem oddSum_sound {s : ℤ} (hs : 0 < s) (a : ℤ) {b : ℤ} (hb : 0 < b) (n : ℕ) :
    Contains s (oddSum s a b n) (logPartial ((a : ℝ)/(b : ℝ)) n/2) := by
  induction n with
  | zero => simpa [oddSum, logPartial] using exact_sound s 0
  | succ n ih =>
    have ht := divInt_sound (by positivity : (0 : ℤ) < 2*n+1) (oddPower_sound hs a hb n)
    have hh := add_sound ih ht
    rw [oddSum]
    convert hh using 1
    simp only [logPartial, Finset.sum_range_succ, logTerm, Int.cast_add, Int.cast_mul,
      Int.cast_ofNat, Int.cast_natCast, Int.cast_one, Nat.cast_add, Nat.cast_mul,
      Nat.cast_ofNat, Nat.cast_one]
    ring

theorem ratio_domain {num den : ℤ} (hd : 0 < den) (hlo : den ≤ num) (hhi : num ≤ 2*den) :
    0 ≤ ((num-den : ℤ) : ℝ)/((num+den : ℤ) : ℝ) ∧
    ((num-den : ℤ) : ℝ)/((num+den : ℤ) : ℝ) ≤ 1/3 := by
  have hb : (0 : ℝ) < ((num+den : ℤ) : ℝ) := by exact_mod_cast (show 0 < num+den by omega)
  have hloR : (den : ℝ) ≤ num := by exact_mod_cast hlo
  have hhiR : (num : ℝ) ≤ 2*den := by exact_mod_cast hhi
  constructor
  · apply div_nonneg _ hb.le
    push_cast
    linarith
  · apply (div_le_iff₀ hb).mpr
    push_cast
    linarith

theorem logRatio_eq_log_div {num den : ℤ} (hn : 0 < num) (hd : 0 < den) :
    logRatio (((num-den : ℤ) : ℝ)/((num+den : ℤ) : ℝ)) =
      Real.log ((num : ℝ)/(den : ℝ)) := by
  have hnR : (0 : ℝ) < num := by exact_mod_cast hn
  have hdR : (0 : ℝ) < den := by exact_mod_cast hd
  have hb : (num : ℝ)+(den : ℝ) ≠ 0 := by linarith
  have hplus : 1+((num-den : ℤ) : ℝ)/((num+den : ℤ) : ℝ) =
      2*(num : ℝ)/((num : ℝ)+(den : ℝ)) := by
    push_cast
    field_simp
    ring
  have hminus : 1-((num-den : ℤ) : ℝ)/((num+den : ℤ) : ℝ) =
      2*(den : ℝ)/((num : ℝ)+(den : ℝ)) := by
    push_cast
    field_simp
    ring
  rw [logRatio, hplus, hminus, ← Real.log_div (by positivity) (by positivity)]
  congr 1
  field_simp
  ring

theorem positiveEval_sound {s num den : ℤ} (hs : 0 < s)
    (hd : 0 < den) (hlo : den ≤ num) (hhi : num ≤ 2*den) :
    Contains s (positiveEval s num den) (Real.log ((num : ℝ)/(den : ℝ))) := by
  have hb : 0 < num+den := by omega
  have hsum := oddSum_sound hs (num-den) hb 26
  have hpow := oddPower_sound hs (num-den) hb 26
  have hdom := ratio_domain hd hlo hhi
  have hr := log26_remainder hdom.1 hdom.2
  rw [logRatio_eq_log_div (by omega) hd] at hr
  have hsR : (0 : ℝ) < s := by exact_mod_cast hs
  have hrem := le_ceilDiv (9*(oddPower s (num-den) (num+den) 26).hi)
    (by norm_num : (0 : ℤ) < 212)
  push_cast at hrem
  have hl := mul_le_mul_of_nonneg_left hr.1 hsR.le
  have hu := mul_le_mul_of_nonneg_left hr.2 hsR.le
  norm_num only [show 2*26+1=53 by norm_num] at hpow
  constructor
  · change ((2*(oddSum s (num-den) (num+den) 26).lo : ℤ) : ℝ) ≤ _
    push_cast
    nlinarith [hsum.1]
  · change _ ≤ ((2*(oddSum s (num-den) (num+den) 26).hi+
      (ceilDiv (9*(oddPower s (num-den) (num+den) 26).hi) 212+2) : ℤ) : ℝ)
    push_cast
    nlinarith [hsum.2, hpow.2]

/-- Exactly the asserted input range of the Python atanh routine. -/
theorem atanhEval_sound {s num den : ℤ} (hs : 0 < s) (hd : 0 < den)
    (hlo : den ≤ 2*num) (hhi : num ≤ 2*den) :
    Contains s (atanhEval s num den) (Real.log ((num : ℝ)/(den : ℝ))) := by
  have hn : 0 < num := by omega
  by_cases he : num = den
  · subst num
    simpa [atanhEval, Real.log_div_self] using exact_sound s 0
  · rw [atanhEval, if_neg he]
    split_ifs with hlt
    · have hh := neg_sound (positiveEval_sound hs hn hlt.le hlo)
      have hnR : (num : ℝ) ≠ 0 := by exact_mod_cast ne_of_gt hn
      have hdR : (den : ℝ) ≠ 0 := by exact_mod_cast ne_of_gt hd
      rw [Real.log_div hdR hnR, neg_sub, ← Real.log_div hnR hdR] at hh
      exact hh
    · exact positiveEval_sound hs hd (by omega) hhi

/-- The source's high-scale log(2) interval is computed, not assumed. -/
def logTwo : Interval := atanhEval (10^24) 2 1

theorem logTwo_sound : Contains (10^24) logTwo (Real.log 2) := by
  simpa [logTwo] using atanhEval_sound
    (by norm_num : (0 : ℤ) < 10^24) (by norm_num : (0 : ℤ) < 1)
    (by norm_num : (1 : ℤ) ≤ 2*2) (by norm_num : (2 : ℤ) ≤ 2*1)

end Logarithm
end Goldbach
