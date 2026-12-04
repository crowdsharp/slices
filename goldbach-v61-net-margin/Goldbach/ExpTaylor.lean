import Goldbach.RankinEvaluatorBridge

/-! Signed exponential Taylor bounds and the verifier's single-rounded
factorial recurrence. The residual domain is explicit. -/
open scoped BigOperators
namespace Goldbach
namespace FixedPoint

/-- One rounding after multiplying by a nonnegative integer numerator and
then dividing by a positive integer denominator. -/
def mulRat (I : Interval) (m d : ℤ) : Interval :=
  ⟨I.lo*m/d, ceilDiv (I.hi*m) d⟩

theorem mulRat_sound {s m d : ℤ} (hm : 0 ≤ m) (hd : 0 < d)
    {I : Interval} {x : ℝ} (hx : Contains s I x) :
    Contains s (mulRat I m d) (x*(m : ℝ)/(d : ℝ)) := by
  have hmR : (0 : ℝ) ≤ m := by exact_mod_cast hm
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  constructor
  · change (((I.lo*m)/d : ℤ) : ℝ) ≤ (s : ℝ)*(x*(m : ℝ)/(d : ℝ))
    have hf := floorDiv_le (I.lo*m) hd
    push_cast at hf
    have hl := hf.trans
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hx.1 hmR) hdR.le)
    simpa only [Int.cast_mul, mul_div_assoc, mul_assoc] using hl
  · change (s : ℝ)*(x*(m : ℝ)/(d : ℝ)) ≤ (ceilDiv (I.hi*m) d : ℝ)
    have hc := le_ceilDiv (I.hi*m) hd
    push_cast at hc
    have hu := (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right hx.2 hmR) hdR.le).trans hc
    simpa only [Int.cast_mul, mul_div_assoc, mul_assoc] using hu

end FixedPoint
namespace RankinSeries
namespace Exponential
open FixedPoint

theorem abs_remainder_le_two (x : ℝ) (n : ℕ)
    (hsmall : |x|/(n+1 : ℕ) ≤ (1 : ℝ)/2) :
    |Real.exp x-expPartial x n| ≤ 2*expTerm |x| n := by
  have hc : ‖(x : ℂ)‖/(n.succ : ℝ) ≤ (1 : ℝ)/2 := by
    simpa only [Complex.norm_real, Real.norm_eq_abs] using hsmall
  have hb := Complex.exp_bound' hc
  have hr : |Real.exp x-∑ k ∈ Finset.range n, x^k/(k.factorial : ℝ)| ≤
      |x|^n/(n.factorial : ℝ)*2 := by
    convert hb using 2 <;> norm_cast
  simpa only [expPartial, expTerm, mul_comm] using hr

/-- Degree 23 Taylor polynomial, with the same conservative remainder as the code. -/
theorem taylor23_remainder {x : ℝ} (hx : |x| ≤ (1 : ℝ)/2) :
    |Real.exp x-expPartial x 24| ≤ 2*expTerm |x| 23 := by
  have ht := abs_remainder_le_two x 24 (by norm_num; linarith)
  have hm := expTerm_succ_le (abs_nonneg x) 23 (by norm_num; linarith)
  linarith

def magnitudeTerm (s r : ℤ) : ℕ → Interval
  | 0 => exact s 1
  | n+1 => mulRat (magnitudeTerm s r n) |r| ((n+1)*s)

def signedTerm (s r : ℤ) (n : ℕ) : Interval :=
  if r < 0 ∧ n % 2 = 1 then neg (magnitudeTerm s r n) else magnitudeTerm s r n

def taylorSum (s r : ℤ) : ℕ → Interval
  | 0 => exact s 1
  | n+1 => add (taylorSum s r n) (signedTerm s r (n+1))

def taylorEval (s r : ℤ) : Interval :=
  let total := taylorSum s r 23
  let rem := 2*(magnitudeTerm s r 23).hi+2
  ⟨total.lo-rem,total.hi+rem⟩

theorem magnitudeTerm_sound {s : ℤ} (hs : 0 < s) (r : ℤ) (n : ℕ) :
    Contains s (magnitudeTerm s r n) (expTerm |(r : ℝ)/(s : ℝ)| n) := by
  have hsR : (0 : ℝ) < s := by exact_mod_cast hs
  induction n with
  | zero => simpa [magnitudeTerm, expTerm] using exact_sound s 1
  | succ n ih =>
    have hd : (0 : ℤ) < ((n : ℤ)+1)*s := mul_pos (by positivity) hs
    have hh := mulRat_sound (abs_nonneg r) hd ih
    rw [magnitudeTerm, expTerm_succ]
    convert hh using 1
    simp only [Int.cast_mul, Int.cast_add, Int.cast_natCast, Int.cast_one, Int.cast_abs,
      Nat.cast_add, Nat.cast_one, abs_div, abs_of_pos hsR]
    field_simp
    ring_nf
    simp

theorem signedTerm_sound {s : ℤ} (hs : 0 < s) (r : ℤ) (n : ℕ) :
    Contains s (signedTerm s r n) (expTerm ((r : ℝ)/(s : ℝ)) n) := by
  have ht := magnitudeTerm_sound hs r n
  have hsR : (0 : ℝ) < s := by exact_mod_cast hs
  by_cases hr : r < 0
  · have hx : (r : ℝ)/(s : ℝ) < 0 := div_neg_of_neg_of_pos (by exact_mod_cast hr) hsR
    by_cases hn : n % 2 = 1
    · have hodd := Nat.odd_iff.mpr hn
      rw [signedTerm, if_pos ⟨hr,hn⟩]
      have hh := neg_sound ht
      simpa only [expTerm, abs_of_neg hx, hodd.neg_pow, neg_div, neg_neg] using hh
    · have heven : Even n := Nat.not_odd_iff_even.mp (fun h => hn (Nat.odd_iff.mp h))
      rw [signedTerm, if_neg (by simp [hn])]
      simpa only [expTerm, abs_of_neg hx, heven.neg_pow] using ht
  · have hx : 0 ≤ (r : ℝ)/(s : ℝ) :=
      div_nonneg (by exact_mod_cast le_of_not_gt hr) hsR.le
    rw [signedTerm, if_neg (by simp [hr])]
    simpa only [abs_of_nonneg hx] using ht

theorem taylorSum_sound {s : ℤ} (hs : 0 < s) (r : ℤ) (n : ℕ) :
    Contains s (taylorSum s r n) (expPartial ((r : ℝ)/(s : ℝ)) (n+1)) := by
  induction n with
  | zero => simpa [taylorSum, expPartial, expTerm] using exact_sound s 1
  | succ n ih =>
    rw [taylorSum, expPartial, Finset.sum_range_succ]
    exact add_sound ih (signedTerm_sound hs r (n+1))

theorem taylorEval_sound {s : ℤ} (hs : 0 < s) (r : ℤ)
    (hr : |(r : ℝ)/(s : ℝ)| ≤ (1 : ℝ)/2) :
    Contains s (taylorEval s r) (Real.exp ((r : ℝ)/(s : ℝ))) := by
  have hp := taylorSum_sound hs r 23
  have ht := magnitudeTerm_sound hs r 23
  have he := abs_le.mp (taylor23_remainder hr)
  have hsR : (0 : ℝ) < s := by exact_mod_cast hs
  have hlo := mul_le_mul_of_nonneg_left he.1 hsR.le
  have hhi := mul_le_mul_of_nonneg_left he.2 hsR.le
  constructor
  · change (((taylorSum s r 23).lo-(2*(magnitudeTerm s r 23).hi+2) : ℤ) : ℝ) ≤ _
    push_cast
    nlinarith [hp.1,ht.2]
  · change _ ≤ (((taylorSum s r 23).hi+(2*(magnitudeTerm s r 23).hi+2) : ℤ) : ℝ)
    push_cast
    nlinarith [hp.2,ht.2]

/-- The strict integer assertion in _taylor_bounds implies the analytic domain. -/
theorem taylorEval_sound_of_assertion {s : ℤ} (hs : 0 < s) (r : ℤ) (hr : |r| < s/2) :
    Contains s (taylorEval s r) (Real.exp ((r : ℝ)/(s : ℝ))) := by
  apply taylorEval_sound hs r
  have hsR : (0 : ℝ) < s := by exact_mod_cast hs
  have hf := floorDiv_le s (by norm_num : (0 : ℤ) < 2)
  have hri : ((|r| : ℤ) : ℝ) ≤ ((s/2 : ℤ) : ℝ) := by exact_mod_cast hr.le
  rw [abs_div, abs_of_pos hsR]
  apply (div_le_iff₀ hsR).mpr
  simp only [Int.cast_abs, Int.cast_ofNat] at hri hf
  linarith

end Exponential
end RankinSeries
end Goldbach
