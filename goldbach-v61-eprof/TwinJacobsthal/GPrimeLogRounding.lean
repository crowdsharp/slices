import TwinJacobsthal.RationalLogFast
import TwinJacobsthal.GPrimeLogTail
import TwinJacobsthal.QCoefficientRounding

open scoped BigOperators
namespace TwinJacobsthal

/-- Rational enclosures with twenty Taylor terms; primality is checked by trial division. -/
def gPrimeLogRationalLower (n : ℕ) : ℚ :=
  if qLeadingPrimeCheck n then
    2*rationalLogLowerFast n (logDyadicExponentPrecise n)/((n:ℚ)*(n-1)) else 0

def gPrimeLogRationalUpper (n : ℕ) : ℚ :=
  if qLeadingPrimeCheck n then
    2*rationalLogUpperFast n (logDyadicExponentPrecise n)/((n:ℚ)*(n-1)) else 0

/-- The floor of the scaled rational bound, evaluated directly by integer division. -/
def gPrimeLogRoundedLower (n : ℕ) : ℤ :=
  if qLeadingPrimeCheck n then
    let k := logDyadicExponentPrecise n
    (2000000000000*(logScaledCore20 6931471803 n k-logScaledRemainder20 n k))/
      ((logScaledDenominator20 n k*n*(n-1):ℕ):ℤ)
  else 0

def gPrimeLogRoundedUpper (n : ℕ) : ℤ :=
  if qLeadingPrimeCheck n then
    let k := logDyadicExponentPrecise n
    (2000000000000*(logScaledCore20 6931471808 n k+logScaledRemainder20 n k))/
      ((logScaledDenominator20 n k*n*(n-1):ℕ):ℤ)
  else 0

/-- Directed integer rounding; the upper unit includes exact-integer endpoints. -/
def gPrimeLogRoundedStep (n : ℕ) (B : ℤ×ℤ) : ℤ×ℤ :=
  (B.1+gPrimeLogRoundedLower n, B.2+gPrimeLogRoundedUpper n+1)

def gPrimeLogRoundedRun (n : ℕ) : ℕ → ℤ×ℤ → ℤ×ℤ
  | 0, B => B
  | k+1, B => gPrimeLogRoundedRun (n+1) k (gPrimeLogRoundedStep n B)

noncomputable section

def GPrimeLogBracket (n : ℕ) (B : ℤ×ℤ) : Prop :=
  (B.1:ℝ)≤1000000000000*gPrimeLogPartial n ∧
    1000000000000*gPrimeLogPartial n≤(B.2:ℝ)

theorem gPrimeLogTerm_rational_bounds (n : ℕ) :
    (gPrimeLogRationalLower n:ℝ)≤gPrimeLogTerm n ∧
      gPrimeLogTerm n≤(gPrimeLogRationalUpper n:ℝ) := by
  by_cases hp : qLeadingPrimeCheck n=true
  · have hn := (qLeadingPrimeCheck_iff n).mp hp
    have hnr : (5:ℝ)≤n := by exact_mod_cast hn.2
    have hlo := rationalLogLowerPrecise_le_log (n:=n) (m:=20) (by omega)
      (le_pow_logDyadicExponentPrecise n)
    have hhi := log_le_rationalLogUpperPrecise (n:=n) (m:=20) (by omega)
      (le_pow_logDyadicExponentPrecise n)
    simp only [gPrimeLogRationalLower, gPrimeLogRationalUpper, hp, Bool.true_eq,
      if_true, gPrimeLogTerm, if_pos hn, gPrimeLogWeight,
      Rat.cast_div, Rat.cast_mul, Rat.cast_sub, Rat.cast_one, Rat.cast_natCast,
      Rat.cast_ofNat]
    rw [rationalLogLowerFast_eq (by omega : 0<n) (le_pow_logDyadicExponentPrecise n),
      rationalLogUpperFast_eq (by omega : 0<n) (le_pow_logDyadicExponentPrecise n)]
    constructor <;> apply div_le_div_of_nonneg_right _ (mul_nonneg (by linarith) (by linarith))
    · linarith
    · linarith
  · have hn : ¬(n.Prime ∧ 5≤n) := by simpa only [qLeadingPrimeCheck_iff] using hp
    simp [gPrimeLogRationalLower, gPrimeLogRationalUpper, hp, gPrimeLogTerm, hn]

theorem rat_floor_real_bounds (q : ℚ) :
    (⌊q⌋:ℝ)≤(q:ℝ) ∧ (q:ℝ)≤(⌊q⌋+1:ℤ) := by
  constructor
  · exact_mod_cast Int.floor_le q
  · exact_mod_cast (Int.lt_floor_add_one q).le

theorem gPrimeLogRoundedLower_eq (n : ℕ) :
    gPrimeLogRoundedLower n=⌊(1000000000000:ℚ)*gPrimeLogRationalLower n⌋ := by
  unfold gPrimeLogRoundedLower gPrimeLogRationalLower
  split_ifs with hp
  · have hn := (qLeadingPrimeCheck_iff n).mp hp
    dsimp only
    rw [← Rat.floor_intCast_div_natCast]
    congr 1
    simp only [rationalLogLowerFast, Int.cast_mul, Int.cast_ofNat,
      Nat.cast_mul, Nat.cast_sub (show 1≤n by omega), Nat.cast_one,
      div_eq_mul_inv, mul_inv_rev]
    ring
  · simp

theorem gPrimeLogRoundedUpper_eq (n : ℕ) :
    gPrimeLogRoundedUpper n=⌊(1000000000000:ℚ)*gPrimeLogRationalUpper n⌋ := by
  unfold gPrimeLogRoundedUpper gPrimeLogRationalUpper
  split_ifs with hp
  · have hn := (qLeadingPrimeCheck_iff n).mp hp
    dsimp only
    rw [← Rat.floor_intCast_div_natCast]
    congr 1
    simp only [rationalLogUpperFast, Int.cast_mul, Int.cast_ofNat,
      Nat.cast_mul, Nat.cast_sub (show 1≤n by omega), Nat.cast_one,
      div_eq_mul_inv, mul_inv_rev]
    ring
  · simp

theorem gPrimeLogRoundedStep_sound (n : ℕ) (B : ℤ×ℤ) (hB : GPrimeLogBracket n B) :
    GPrimeLogBracket (n+1) (gPrimeLogRoundedStep n B) := by
  have hlo := (rat_floor_real_bounds ((1000000000000:ℚ)*gPrimeLogRationalLower n)).1
  have hhi := (rat_floor_real_bounds ((1000000000000:ℚ)*gPrimeLogRationalUpper n)).2
  simp only [Rat.cast_mul, Rat.cast_ofNat, Int.cast_add, Int.cast_one] at hlo hhi
  have ht := gPrimeLogTerm_rational_bounds n
  have he : gPrimeLogPartial (n+1)=gPrimeLogPartial n+gPrimeLogTerm n :=
    Finset.sum_range_succ _ _
  rcases hB with ⟨hBl,hBu⟩
  simp only [GPrimeLogBracket, gPrimeLogRoundedStep, Prod.fst, Prod.snd,
    Int.cast_add, Int.cast_one, he, gPrimeLogRoundedLower_eq, gPrimeLogRoundedUpper_eq]
  constructor <;> linarith

theorem gPrimeLogRoundedRun_sound (n k : ℕ) (B : ℤ×ℤ) (hB : GPrimeLogBracket n B) :
    GPrimeLogBracket (n+k) (gPrimeLogRoundedRun n k B) := by
  induction k generalizing n B with
  | zero => simpa [gPrimeLogRoundedRun] using hB
  | succ k ih =>
    have h := ih (n+1) (gPrimeLogRoundedStep n B) (gPrimeLogRoundedStep_sound n B hB)
    simpa only [gPrimeLogRoundedRun, Nat.add_assoc, Nat.add_comm 1 k] using h

theorem gPrimeLogBracket_zero : GPrimeLogBracket 0 (0,0) := by
  simp [GPrimeLogBracket, gPrimeLogPartial]

theorem gPrimeLogBracket_step {n k : ℕ} {B C : ℤ×ℤ}
    (hB : GPrimeLogBracket n B) (hc : gPrimeLogRoundedRun n k B=C) :
    GPrimeLogBracket (n+k) C := by
  rw [← hc]
  exact gPrimeLogRoundedRun_sound n k B hB

end
end TwinJacobsthal
