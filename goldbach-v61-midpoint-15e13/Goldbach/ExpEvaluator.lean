import Goldbach.ExpRangeReduction

/-! Pure models of _exp_point_hi and exp_iv, conditional on the log(2)
enclosure and the source's residual assertions. -/
namespace Goldbach
namespace FixedPoint

def rescaleDown (I : Interval) (q : ℤ) : Interval := divInt I q

theorem rescaleDown_sound {s q : ℤ} (hq : 0 < q) {I : Interval} {x : ℝ}
    (hx : Contains (s*q) I x) : Contains s (rescaleDown I q) x := by
  have hh := divInt_sound hq hx
  have hqR : (q : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt hq)
  have he : (s : ℝ)*(q : ℝ)*(x/(q : ℝ)) = (s : ℝ)*x := by
    field_simp
    ring
  simpa only [Contains, rescaleDown, Int.cast_mul, he] using hh

def clipLower (I : Interval) : Interval := ⟨max 0 I.lo,I.hi⟩

theorem clipLower_sound {s : ℤ} (hs : 0 ≤ s) {I : Interval} {x : ℝ}
    (hx : Contains s I x) (hx0 : 0 ≤ x) : Contains s (clipLower I) x := by
  have hsR : (0 : ℝ) ≤ s := by exact_mod_cast hs
  exact ⟨by simpa [clipLower, max_le_iff] using And.intro (mul_nonneg hsR hx0) hx.1, hx.2⟩

end FixedPoint
namespace RankinSeries
namespace Exponential
open FixedPoint

def logMid (L : Interval) : ℤ := (L.lo+L.hi)/2
def reductionIndex (x : ℤ) (L : Interval) : ℤ := (x+logMid L/2)/logMid L

def pointEval (s x : ℤ) (L : Interval) : Interval :=
  if x = 0 then exact s 1 else reducedEval s x (reductionIndex x L) L

/-- The positive denominator required by idiv_floor and both local assertions.
The zero shortcut needs none of these checks. -/
def PointDomain (s x : ℤ) (L : Interval) : Prop :=
  x = 0 ∨ (0 < logMid L ∧
    |(residual x (reductionIndex x L) L).lo| < s/2 ∧
    |(residual x (reductionIndex x L) L).hi| < s/2)

theorem pointEval_sound {s : ℤ} (hs : 0 < s) (x : ℤ) {L : Interval}
    (hL : Contains s L (Real.log 2)) (hd : PointDomain s x L) :
    Contains s (pointEval s x L) (Real.exp ((x : ℝ)/(s : ℝ))) := by
  by_cases hx : x = 0
  · subst x
    simpa [pointEval] using exact_sound s 1
  · rcases hd with hzero | ⟨_,hlo,hhi⟩
    · exact False.elim (hx hzero)
    · simpa only [pointEval, if_neg hx] using
        reducedEval_sound hs x (reductionIndex x L) hL hlo hhi

def intervalEval (s q : ℤ) (L I : Interval) : Interval :=
  clipLower (rescaleDown
    ⟨(pointEval (s*q) (I.lo*q) L).lo,(pointEval (s*q) (I.hi*q) L).hi⟩ q)

theorem scaled_point_eq {s q : ℤ} (hq : 0 < q) (a : ℤ) :
    ((a*q : ℤ) : ℝ)/((s*q : ℤ) : ℝ) = (a : ℝ)/(s : ℝ) := by
  have hqR : (q : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt hq)
  push_cast
  exact mul_div_mul_right _ _ hqR

theorem intervalEval_sound {s q : ℤ} (hs : 0 < s) (hq : 0 < q)
    {L I : Interval} {x : ℝ} (hL : Contains (s*q) L (Real.log 2))
    (hx : Contains s I x)
    (hlo : PointDomain (s*q) (I.lo*q) L) (hhi : PointDomain (s*q) (I.hi*q) L) :
    Contains s (intervalEval s q L I) (Real.exp x) := by
  have hsQ : 0 < s*q := mul_pos hs hq
  have hsQR : (0 : ℝ) ≤ (s*q : ℤ) := by exact_mod_cast hsQ.le
  have hl := pointEval_sound hsQ (I.lo*q) hL hlo
  have hu := pointEval_sound hsQ (I.hi*q) hL hhi
  rw [scaled_point_eq hq] at hl hu
  have hb := contains_bounds hs hx
  apply clipLower_sound hs.le _ (Real.exp_pos x).le
  apply rescaleDown_sound hq
  exact ⟨hl.1.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hb.1) hsQR),
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hb.2) hsQR).trans hu.2⟩

/-- Actual low/high scales of revision 4. The log(2) enclosure and endpoint
domain predicates have deliberately not been replaced by unchecked literals. -/
theorem revision4_exp_sound {L I : Interval} {x : ℝ}
    (hL : Contains (10^24) L (Real.log 2)) (hx : Contains (10^15) I x)
    (hlo : PointDomain (10^24) (I.lo*10^9) L)
    (hhi : PointDomain (10^24) (I.hi*10^9) L) :
    Contains (10^15) (intervalEval (10^15) (10^9) L I) (Real.exp x) := by
  refine intervalEval_sound (by norm_num) (by norm_num) ?_ hx ?_ ?_
  · norm_num at *
    exact hL
  · norm_num at *
    exact hlo
  · norm_num at *
    exact hhi

end Exponential
end RankinSeries
end Goldbach
