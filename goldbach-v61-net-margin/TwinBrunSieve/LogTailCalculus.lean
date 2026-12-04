import TwinBrunSieve.LaurentPrimeCoefficients
import TwinBrunSieve.LinearKernel
import Mathlib.Analysis.SumIntegralComparisons

namespace TwinBrunSieve
open Set Filter MeasureTheory
open scoped BigOperators Topology

noncomputable def logTailWeight (k : ℕ) (x : ℝ) : ℝ := (Real.log x)^k/x^2
noncomputable def logTailPrimitive1 (x : ℝ) : ℝ := (Real.log x+1)/x
noncomputable def logTailPrimitive2 (x : ℝ) : ℝ := ((Real.log x)^2+2*Real.log x+2)/x

theorem logTailWeight_hasDerivAt (k : ℕ) {x : ℝ} (hx : 0<x) :
    HasDerivAt (logTailWeight k)
      (((k : ℝ)*(Real.log x)^(k-1)-2*(Real.log x)^k)/x^3) x := by
  have h := (((Real.hasDerivAt_log (ne_of_gt hx)).pow k).div
    ((hasDerivAt_id x).pow 2) (ne_of_gt (sq_pos_of_pos hx)))
  convert h using 1
  simp only [logTailWeight,id_eq]
  field_simp
  ring

theorem logTailWeight_one_antitone {a : ℝ} (ha : 0<a) (hl : 1 ≤ Real.log a) :
    AntitoneOn (logTailWeight 1) (Ici a) := by
  apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici a)
  · intro x hx
    exact (logTailWeight_hasDerivAt 1 (lt_of_lt_of_le ha hx)).continuousAt.continuousWithinAt
  · intro x hx
    exact (logTailWeight_hasDerivAt 1 (lt_trans ha (by simpa using hx))).hasDerivWithinAt
  · intro x hx
    have hax : a<x := by simpa using hx
    have hlog : 1 ≤ Real.log x := hl.trans (Real.log_le_log ha hax.le)
    apply div_nonpos_of_nonpos_of_nonneg
    · norm_num; linarith
    · exact pow_nonneg (le_of_lt (lt_trans ha hax)) 3

theorem logTailWeight_two_antitone {a : ℝ} (ha : 0<a) (hl : 1 ≤ Real.log a) :
    AntitoneOn (logTailWeight 2) (Ici a) := by
  apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici a)
  · intro x hx
    exact (logTailWeight_hasDerivAt 2 (lt_of_lt_of_le ha hx)).continuousAt.continuousWithinAt
  · intro x hx
    exact (logTailWeight_hasDerivAt 2 (lt_trans ha (by simpa using hx))).hasDerivWithinAt
  · intro x hx
    have hax : a<x := by simpa using hx
    have hlog : 1 ≤ Real.log x := hl.trans (Real.log_le_log ha hax.le)
    apply div_nonpos_of_nonpos_of_nonneg
    · norm_num; nlinarith
    · exact pow_nonneg (le_of_lt (lt_trans ha hax)) 3

theorem logTailPrimitive1_hasDerivAt {x : ℝ} (hx : 0<x) :
    HasDerivAt logTailPrimitive1 (-logTailWeight 1 x) x := by
  have h := ((Real.hasDerivAt_log (ne_of_gt hx)).add_const 1).div (hasDerivAt_id x) (ne_of_gt hx)
  convert h using 1
  unfold logTailWeight
  simp only [id_eq]
  field_simp

theorem logTailPrimitive2_hasDerivAt {x : ℝ} (hx : 0<x) :
    HasDerivAt logTailPrimitive2 (-logTailWeight 2 x) x := by
  have h := ((((Real.hasDerivAt_log (ne_of_gt hx)).pow 2).add
    ((Real.hasDerivAt_log (ne_of_gt hx)).const_mul 2)).add_const 2).div
    (hasDerivAt_id x) (ne_of_gt hx)
  convert h using 1
  unfold logTailWeight
  simp only [id_eq]
  field_simp

/-- A decreasing summand with a nonnegative antiderivative tail
has a finite-sum bound independent of the upper cutoff. -/
theorem decreasing_sum_le_primitive {f Q : ℝ → ℝ} {a : ℝ}
    (hf : AntitoneOn f (Ici a))
    (hQ : ∀ x, a ≤ x → 0 ≤ Q x)
    (hd : ∀ x, a ≤ x → HasDerivAt Q (-f x) x) (m : ℕ) :
    (∑ i ∈ Finset.range m, f (a+(i+1 : ℕ))) ≤ Q a := by
  have hab : a ≤ a+(m : ℝ) := le_add_of_nonneg_right (Nat.cast_nonneg m)
  have hf' : AntitoneOn f (Icc a (a+(m : ℝ))) := hf.mono (fun x hx => hx.1)
  have hint : IntervalIntegrable f volume a (a+(m : ℝ)) := by
    apply AntitoneOn.intervalIntegrable
    simpa only [uIcc_of_le hab] using hf'
  have hi : (∫ x in a..a+(m : ℝ), f x) = Q a-Q (a+(m : ℝ)) := by
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun x => -Q x) (f' := f)
      (fun x hx => by
        have hx' : a ≤ x := (uIcc_of_le hab ▸ hx).1
        simpa only [neg_neg] using (hd x hx').neg) hint
    simpa only [neg_sub_neg] using h
  exact hf'.sum_le_integral.trans (by rw [hi]; linarith [hQ _ hab])

end TwinBrunSieve
