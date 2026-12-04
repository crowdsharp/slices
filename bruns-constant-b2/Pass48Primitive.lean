import Pass48CardinalKernel

namespace TwinBrunSieve.Certificate48
open Set MeasureTheory

/-- The primitive intended for the Beurling sign approximant. Its error bound is not assumed. -/
noncomputable def signPrimitive (x : ℝ) : ℝ := 2*∫ t in (0 : ℝ)..x, realKernel t

theorem signPrimitive_zero : signPrimitive 0 = 0 := by simp [signPrimitive]

theorem signPrimitive_hasDerivAt (x : ℝ) :
    HasDerivAt signPrimitive (2*realKernel x) x := by
  exact (intervalIntegral.integral_hasDerivAt_right
    (realKernel_continuous.intervalIntegrable 0 x)
    realKernel_continuous.aestronglyMeasurable.stronglyMeasurableAtFilter
    realKernel_continuous.continuousAt).const_mul 2

theorem signPrimitive_continuous : Continuous signPrimitive :=
  continuous_iff_continuousAt.mpr (fun x => (signPrimitive_hasDerivAt x).continuousAt)

theorem signPrimitive_odd (x : ℝ) : signPrimitive (-x) = -signPrimitive x := by
  have h := intervalIntegral.integral_comp_neg realKernel (a := (0 : ℝ)) (b := x)
  simp only [realKernel_even,neg_zero] at h
  rw [intervalIntegral.integral_symm 0 (-x)] at h
  dsimp only [signPrimitive]
  linarith

end TwinBrunSieve.Certificate48
