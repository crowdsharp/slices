import Pass58InverseSquareTail

namespace TwinBrunSieve.Certificate58
open Set MeasureTheory Filter Topology
open Certificate48 Certificate49 Certificate50 Certificate51 Certificate53 Certificate54 Certificate55 Certificate56 Certificate57

theorem squareCorrection_cosine_identity (k : ℝ) :
    k*(∫ v in (0 : ℝ)..1, squareCorrection v*Real.cos (k*v)) =
      -Real.sin k-(∫ v in (0 : ℝ)..1, squareCorrectionSlope v*Real.sin (k*v)) := by
  have hs : Continuous (fun v : ℝ => Real.sin (k*v)) := by fun_prop
  have hc : Continuous (fun v : ℝ => k*Real.cos (k*v)) := by fun_prop
  have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (a := (0 : ℝ)) (b := 1)
    (u := squareCorrection) (u' := squareCorrectionSlope)
    (v := fun v => Real.sin (k*v)) (v' := fun v => k*Real.cos (k*v))
    (by simpa using squareCorrection_continuousOn) hs.continuousOn
    (by intro v hv; exact squareCorrection_hasDerivAt (by simpa using hv))
    (by intro v _; simpa [mul_comm] using ((hasDerivAt_id v).const_mul k).sin)
    squareCorrectionSlope_intervalIntegrable (hc.intervalIntegrable 0 1)
  have he : (fun v => squareCorrection v*(k*Real.cos (k*v))) =
      (fun v => k*(squareCorrection v*Real.cos (k*v))) := by funext v; ring
  rw [he,intervalIntegral.integral_const_mul] at h
  simpa [squareCorrection_endpoints.2] using h

theorem correctionExtension_cosine_split (k : ℝ) :
    (∫ v : ℝ, correctionExtension v*Real.cos (k*v)) =
      (∫ v in (0 : ℝ)..1, squareCorrection v*Real.cos (k*v))-
      (∫ v in Ioi (1 : ℝ), (1/v^2)*Real.cos (k*v)) := by
  have he : (fun v => correctionExtension v*Real.cos (k*v)) =
      (fun v => (Ioc (0 : ℝ) 1).indicator (fun u => squareCorrection u*Real.cos (k*u)) v-
        (Ioi (1 : ℝ)).indicator (fun u : ℝ => (1/u^2)*Real.cos (k*u)) v) := by
    funext v
    by_cases h0 : v ∈ Ioc (0 : ℝ) 1 <;> by_cases h1 : v ∈ Ioi (1 : ℝ) <;>
      simp [correctionExtension,h0,h1,sub_mul]
  have hi := (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
    (squareCorrection_intervalIntegrable.mul_continuousOn (by fun_prop : ContinuousOn (fun v : ℝ => Real.cos (k*v)) (uIcc 0 1)))
  rw [he,integral_sub (hi.integrable_indicator measurableSet_Ioc)
    ((inverse_square_cosine_integrable k).integrable_indicator measurableSet_Ioi),
    integral_indicator measurableSet_Ioc,integral_indicator measurableSet_Ioi,
    ← intervalIntegral.integral_of_le zero_le_one]

end TwinBrunSieve.Certificate58
