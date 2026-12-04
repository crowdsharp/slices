import Pass90FiniteBase
import Pass90FiniteMass
import Pass90BiasAlgebra

namespace TwinBrunSieve.Certificate90Fourier
open Certificate76

theorem finite_cutoff_large {y : ℝ} (hy : 0<y) (hl : 270≤Real.log y) : 10^19≤regularQ y := by
  have h := finite_length_large hy (by linarith : 250≤Real.log y)
  have hs : 10^19≤Real.sqrt (y/6) := (Real.le_sqrt (by norm_num) (by positivity)).2 (by linarith only [h])
  unfold regularQ; linarith only [hs]

theorem finite_denominator {y : ℝ} (hy : 0<y) (hl : 270≤Real.log y) :
    Real.log y*(Real.log y+1061/100) ≤ (4/actualSieveA2)*
      (weightedFiveRoughJ regularTheta (regularQ y)+finiteExtraMass (regularQ y)) := by
  let l := Real.log y
  let t := Real.log (regularQ y)
  have hl' : 270≤l := hl
  have ht : l/2-337/1000≤t := by
    dsimp only [l,t]; rw [regularQ_log hy]; linarith only [finite_kernel_inputs.1]
  have hQ := finite_cutoff_large hy hl
  have hb := finite_base_lower (by linarith only [hQ] : 1000≤regularQ y)
  have he := finite_extra_lower hQ (show 2≤t by linarith)
  have ha : 0<actualSieveA2 := laurent_leading_coefficient_pos
  have hnum : l*(l+1061/100) ≤ 4*((t^2+5298/1000*t-20)+438/1000*(2*t-4)) := by
    have hsq := pow_le_pow_left₀ (by linarith only [hl'] : 0≤l/2-337/1000) ht 2
    nlinarith only [hsq,ht,hl']
  have h' := mul_le_mul_of_nonneg_left hnum ha.le
  rw [div_mul_eq_mul_div,le_div_iff₀ ha]
  change actualSieveA2*(t^2+5298/1000*t-20) ≤ _ at hb
  change 438/1000*actualSieveA2*(2*t-4) ≤ _ at he
  change l*(l+1061/100)*actualSieveA2 ≤ _
  linarith only [h',hb,he]
end TwinBrunSieve.Certificate90Fourier
