import Oppermann.Window2Constants
import Mathlib.Analysis.Calculus.MeanValue

/-! The leading conditioned-denominator shape grows across 1 <= u <= 2. -/
namespace Subcubic.Wheel210

noncomputable def subtractionMainShape (u : ℝ) : ℝ :=
  u-(10333/10000)*(u*Real.log u-u+1)

theorem subtractionMainShape_hasDerivAt {u : ℝ} (hu : 0 < u) :
    HasDerivAt subtractionMainShape (1-(10333/10000)*Real.log u) u := by
  have hd := (hasDerivAt_id u).sub
    (((((hasDerivAt_id u).mul (Real.hasDerivAt_log hu.ne')).sub (hasDerivAt_id u)).add_const 1).const_mul (10333/10000))
  convert hd using 1
  simp only [id_eq]
  field_simp

theorem subtractionMainShape_slope_lower {u : ℝ} (hu : u ∈ Set.Icc (1:ℝ) 2) :
    (7/25:ℝ) < 1-(10333/10000)*Real.log u := by
  have hl := (Real.log_le_log (by linarith [hu.1] : 0 < u) hu.2).trans_lt
    Oppermann.Window2.log_two_bounds.2
  norm_num at hl
  linarith

theorem subtractionMainShape_strictMono :
    StrictMonoOn subtractionMainShape (Set.Icc (1:ℝ) 2) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
    (fun u hu => (subtractionMainShape_hasDerivAt (by linarith [hu.1])).continuousAt.continuousWithinAt)
  intro u hu
  rw [interior_Icc] at hu
  rw [(subtractionMainShape_hasDerivAt (by linarith [hu.1])).deriv]
  have h := subtractionMainShape_slope_lower ⟨hu.1.le,hu.2.le⟩
  linarith

theorem subtractionMainShape_one_le {u : ℝ} (hu : u ∈ Set.Icc (1:ℝ) 2) :
    1 ≤ subtractionMainShape u := by
  have h := subtractionMainShape_strictMono.monotoneOn (by norm_num : (1:ℝ) ∈ Set.Icc 1 2) hu hu.1
  simpa [subtractionMainShape] using h

theorem large_prime_log_ratio_bounds {W z : ℝ}
    (hz : 1 < z) (hzW : z ≤ W) (hWz : W < z^2) :
    1 ≤ Real.log W/Real.log z ∧ Real.log W/Real.log z < 2 := by
  have hz0 : 0 < z := by linarith
  have hW0 := hz0.trans_le hzW
  have hLz := Real.log_pos hz
  constructor
  · exact (one_le_div hLz).mpr (Real.log_le_log hz0 hzW)
  · apply (div_lt_iff₀ hLz).mpr
    have h := Real.log_lt_log hW0 hWz
    rw [Real.log_pow] at h
    norm_num at h
    exact h

end Subcubic.Wheel210
