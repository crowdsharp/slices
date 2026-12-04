import Pass56MixedIdentity

namespace TwinBrunSieve.Certificate56
open Set MeasureTheory
open Certificate48 Certificate49 Certificate50 Certificate51 Certificate54 Certificate55

/-- The exact first correction is negative and of order inverse length. -/
theorem mixedEnergy_second_identity {ell : ℝ} (hell : 0 < ell) :
    mixedEnergy ell = signPrimitive ell/2-1/(2*Real.pi^2*ell)+
      (∫ v in (0 : ℝ)..1, profileCurvature v*Real.sin ((2*Real.pi*ell)*v))/
        (4*Real.pi^3*ell^2) := by
  rw [mixedEnergy_eq_sign_sub_sine hell.le]
  have h := profile_sine_second_identity (2*Real.pi*ell)
  have he : (∫ v in (0 : ℝ)..1, vaalerJhatContinuous v*Real.sin ((2*Real.pi*ell)*v)) =
      ((2*Real.pi*ell)-(∫ v in (0 : ℝ)..1, profileCurvature v*Real.sin ((2*Real.pi*ell)*v)))/
        (2*Real.pi*ell)^2 := by
    apply (eq_div_iff (by positivity : (2*Real.pi*ell)^2 ≠ 0)).mpr
    simpa only [mul_comm] using h
  rw [he]
  field_simp
  <;> ring

end TwinBrunSieve.Certificate56
