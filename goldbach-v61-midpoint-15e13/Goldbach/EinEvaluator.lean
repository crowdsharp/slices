import Goldbach.FixedPointRecurrence

/-! Checked finite recurrences for powers, factorial terms and the complete
34-term positive Ein evaluator, including its two-unit outward padding. -/
open scoped BigOperators
namespace Goldbach
namespace RankinSeries
namespace Evaluation
open FixedPoint

def power (s : ℤ) (I : Interval) : ℕ → Interval
  | 0 => exact s 1
  | n+1 => mulCode s (power s I n) I

def term (s : ℤ) (I : Interval) : ℕ → Interval
  | 0 => exact s 1
  | n+1 => divInt (mulCode s (term s I n) I) (n+1)

def einSum (s : ℤ) (I : Interval) : ℕ → Interval
  | 0 => exact s 0
  | n+1 => add (einSum s I n) (divInt (term s I (n+1)) (n+1))

def einEval (s : ℤ) (I : Interval) : Interval :=
  ⟨(einSum s I 34).lo, (einSum s I 34).hi+2*(term s I 34).hi+2⟩

theorem power_sound {s : ℤ} (hs : 0 < s) {I : Interval} {x : ℝ}
    (hx : Contains s I x) (n : ℕ) : Contains s (power s I n) (x^n) := by
  induction n with
  | zero => simpa only [power, pow_zero, Int.cast_one] using exact_sound s 1
  | succ n ih => simpa only [power, pow_succ] using mulCode_sound hs ih hx

theorem term_sound {s : ℤ} (hs : 0 < s) {I : Interval} {x : ℝ}
    (hx : Contains s I x) (n : ℕ) : Contains s (term s I n) (expTerm x n) := by
  induction n with
  | zero => simpa [term, expTerm] using exact_sound s 1
  | succ n ih =>
    rw [term, expTerm_succ]
    have hd := divInt_sound (by positivity : (0 : ℤ) < (n : ℤ)+1) (mulCode_sound hs ih hx)
    simpa only [Int.cast_add, Int.cast_natCast, Int.cast_one, Nat.cast_add, Nat.cast_one] using hd

theorem einSum_sound {s : ℤ} (hs : 0 < s) {I : Interval} {x : ℝ}
    (hx : Contains s I x) (n : ℕ) : Contains s (einSum s I n) (einPartial x n) := by
  induction n with
  | zero => simpa [einSum, einPartial] using exact_sound s 0
  | succ n ih =>
    rw [einSum, einPartial, Finset.sum_range_succ]
    have ht := divInt_sound (by positivity : (0 : ℤ) < (n : ℤ)+1) (term_sound hs hx (n+1))
    exact add_sound ih (by simpa only [einTerm, Int.cast_add, Int.cast_natCast,
      Int.cast_one, Nat.cast_add, Nat.cast_one] using ht)

/-- Unlike the earlier rounded enclosure, this theorem proves the finite
recurrence endpoints rather than assuming them. -/
theorem einEval_sound {s : ℤ} (hs : 0 < s) {I : Interval} {x : ℝ}
    (hx : Contains s I x) (hx0 : 0 ≤ x) (hx4 : x ≤ 4) :
    Contains s (einEval s I) (ein x) := by
  have hp := einSum_sound hs hx 34
  have ht := term_sound hs hx 34
  have he := ein_34_enclosure hx0 hx4
  have hsR : (0 : ℝ) < s := by exact_mod_cast hs
  constructor
  · exact hp.1.trans (mul_le_mul_of_nonneg_left he.1 hsR.le)
  · change (s : ℝ)*ein x ≤ ((einSum s I 34).hi+2*(term s I 34).hi+2 : ℤ)
    push_cast
    have hm := mul_le_mul_of_nonneg_left he.2 hsR.le
    nlinarith [hp.2,ht.2]

/-- The verifier's endpoint assertions imply the mathematical input domain. -/
theorem einEval_sound_of_assertions {s : ℤ} (hs : 0 < s) {I : Interval} {x : ℝ}
    (hx : Contains s I x) (hlo : 0 ≤ I.lo) (hhi : I.hi ≤ 4*s) :
    Contains s (einEval s I) (ein x) := by
  have hsR : (0 : ℝ) < s := by exact_mod_cast hs
  have hloR : (0 : ℝ) ≤ I.lo := by exact_mod_cast hlo
  have hhiR : (I.hi : ℝ) ≤ 4*(s : ℝ) := by exact_mod_cast hhi
  apply einEval_sound hs hx
  · nlinarith [hx.1]
  · nlinarith [hx.2]

/-- All sixteen EIN_TAB inputs are covered with their exact rational constructors. -/
theorem ein_grid_sound {s : ℤ} (hs : 0 < s) {i : ℕ} (hi : i < 16) :
    Contains s (einEval s (rational s ((6+2*i : ℕ) : ℤ) 10))
      (ein (Revision4.alpha i)) := by
  have hα : Contains s (rational s ((6+2*i : ℕ) : ℤ) 10) (Revision4.alpha i) := by
    simpa only [Revision4.alpha, Int.cast_natCast, Int.cast_ofNat] using
      rational_sound s ((6+2*i : ℕ) : ℤ) (by norm_num : (0 : ℤ) < 10)
  exact einEval_sound hs hα (revision4_alpha_range hi).1 (revision4_alpha_range hi).2

end Evaluation
end RankinSeries
end Goldbach
