import Goldbach.ExpTaylor

/-! Exact signed scaling, exponential range reduction, and dyadic reconstruction.
The log(2) enclosure and the two residual domain checks are explicit inputs. -/
namespace Goldbach
namespace FixedPoint

def scaleInt (I : Interval) (k : ℤ) : Interval :=
  if 0 ≤ k then ⟨k*I.lo,k*I.hi⟩ else ⟨k*I.hi,k*I.lo⟩

theorem scaleInt_sound {s : ℤ} {I : Interval} {x : ℝ}
    (hx : Contains s I x) (k : ℤ) : Contains s (scaleInt I k) ((k : ℝ)*x) := by
  by_cases hk : 0 ≤ k
  · have hkR : (0 : ℝ) ≤ k := by exact_mod_cast hk
    simp only [Contains, scaleInt, if_pos hk, Int.cast_mul]
    constructor <;> nlinarith [mul_le_mul_of_nonneg_left hx.1 hkR,
      mul_le_mul_of_nonneg_left hx.2 hkR]
  · have hkR : (k : ℝ) ≤ 0 := by exact_mod_cast (le_of_not_ge hk)
    simp only [Contains, scaleInt, if_neg hk, Int.cast_mul]
    constructor <;> nlinarith [mul_le_mul_of_nonpos_left hx.1 hkR,
      mul_le_mul_of_nonpos_left hx.2 hkR]

end FixedPoint
namespace RankinSeries
namespace Exponential
open FixedPoint

def residual (x k : ℤ) (L : Interval) : Interval := sub (point x) (scaleInt L k)

theorem residual_sound {s : ℤ} (hs : 0 < s) (x k : ℤ) {L : Interval}
    (hL : Contains s L (Real.log 2)) :
    Contains s (residual x k L) ((x : ℝ)/(s : ℝ)-(k : ℝ)*Real.log 2) :=
  sub_sound (point_sound hs x) (scaleInt_sound hL k)

noncomputable def dyadicFactor (k : ℤ) : ℝ :=
  if 0 ≤ k then (2 : ℝ)^k.toNat else 1/(2 : ℝ)^(-k).toNat

theorem exp_log_two_int (k : ℤ) : Real.exp ((k : ℝ)*Real.log 2) = dyadicFactor k := by
  by_cases hk : 0 ≤ k
  · have he : (k : ℝ) = (k.toNat : ℝ) := by
      exact_mod_cast (Int.toNat_of_nonneg hk).symm
    rw [dyadicFactor, if_pos hk, he, Real.exp_nat_mul,
      Real.exp_log (by norm_num : (0 : ℝ) < 2)]
  · have hk' : 0 ≤ -k := by omega
    have he : (k : ℝ) = -(((-k).toNat : ℕ) : ℝ) := by
      have hi : -k = ((-k).toNat : ℤ) := (Int.toNat_of_nonneg hk').symm
      have hr : -(k : ℝ) = ((-k).toNat : ℝ) := by exact_mod_cast hi
      linarith
    rw [dyadicFactor, if_neg hk, he, neg_mul, Real.exp_neg, Real.exp_nat_mul,
      Real.exp_log (by norm_num : (0 : ℝ) < 2), one_div]

theorem exp_reconstruct (x : ℝ) (k : ℤ) :
    Real.exp (x-(k : ℝ)*Real.log 2)*dyadicFactor k = Real.exp x := by
  rw [← exp_log_two_int, ← Real.exp_add]
  congr 1
  ring

def dyadicScale (I : Interval) (k : ℤ) : Interval :=
  if 0 ≤ k then scaleInt I (2^k.toNat) else divInt I (2^(-k).toNat)

theorem dyadicScale_sound {s : ℤ} {I : Interval} {x : ℝ}
    (hx : Contains s I x) (k : ℤ) :
    Contains s (dyadicScale I k) (x*dyadicFactor k) := by
  by_cases hk : 0 ≤ k
  · rw [dyadicScale, dyadicFactor, if_pos hk, if_pos hk]
    simpa only [Int.cast_pow, Int.cast_ofNat, mul_comm] using scaleInt_sound hx (2^k.toNat)
  · rw [dyadicScale, dyadicFactor, if_neg hk, if_neg hk]
    simpa only [Int.cast_pow, Int.cast_ofNat, mul_one_div] using
      divInt_sound (by positivity : (0 : ℤ) < 2^(-k).toNat) hx

def residualEval (s : ℤ) (R : Interval) : Interval :=
  ⟨(taylorEval s R.lo).lo,(taylorEval s R.hi).hi⟩

theorem residualEval_sound {s : ℤ} (hs : 0 < s) {R : Interval} {r : ℝ}
    (hR : Contains s R r) (hlo : |R.lo| < s/2) (hhi : |R.hi| < s/2) :
    Contains s (residualEval s R) (Real.exp r) := by
  have hl := taylorEval_sound_of_assertion hs R.lo hlo
  have hu := taylorEval_sound_of_assertion hs R.hi hhi
  have hb := contains_bounds hs hR
  have hsR : (0 : ℝ) ≤ s := by exact_mod_cast hs.le
  exact ⟨hl.1.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hb.1) hsR),
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hb.2) hsR).trans hu.2⟩

def reducedEval (s x k : ℤ) (L : Interval) : Interval :=
  dyadicScale (residualEval s (residual x k L)) k

theorem reducedEval_sound {s : ℤ} (hs : 0 < s) (x k : ℤ) {L : Interval}
    (hL : Contains s L (Real.log 2))
    (hlo : |(residual x k L).lo| < s/2) (hhi : |(residual x k L).hi| < s/2) :
    Contains s (reducedEval s x k L) (Real.exp ((x : ℝ)/(s : ℝ))) := by
  have hh := dyadicScale_sound (residualEval_sound hs (residual_sound hs x k hL) hlo hhi) k
  simpa only [reducedEval, exp_reconstruct] using hh

end Exponential
end RankinSeries
end Goldbach
