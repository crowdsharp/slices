import HedgeRegretDag.Specs
import Mathlib.Probability.Moments.SubGaussian
import Mathlib.Probability.ProbabilityMassFunction.Integrals
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

open scoped Classical

namespace HedgeRegretDag.HoeffdingUnitLossCgfEighthWitness

/- Adapted from accepted CrowdSharp record #5455. -/
open MeasureTheory ProbabilityTheory in
private theorem boundedCGF {ι : Type*} [Fintype ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    (p X : ι → ℝ) (t : ℝ) (hp : ∀ i,0≤p i) (hX : ∀ i,X i ∈ Set.Icc 0 1)
    (h1 : ∑ i,p i=1) : Real.log (∑ i,p i*Real.exp (t*X i)) ≤ t*(∑ i,p i*X i)+t^2/8 := by
  classical
  let P := PMF.ofFintype (fun i => ENNReal.ofReal (p i)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => hp i),h1,ENNReal.ofReal_one])
  have integ (f : ι → ℝ) : ∫ i,f i ∂P.toMeasure = ∑ i,p i*f i := by
    rw [P.integral_eq_sum]
    simp [P,ENNReal.toReal_ofReal,hp,smul_eq_mul]
  have subG := hasSubgaussianMGF_of_mem_Icc (μ:=P.toMeasure) (X:=X)
    (measurable_of_finite X).aemeasurable (Filter.Eventually.of_forall hX)
  have bound := subG.mgf_le t
  change (∫ i,Real.exp (t*(X i-∫ j,X j ∂P.toMeasure)) ∂P.toMeasure) ≤ _ at bound
  rw [integ,integ] at bound
  let μ := ∑ i,p i*X i
  have fac (i) : p i*Real.exp (t*(X i-μ)) = p i*Real.exp (t*X i)*Real.exp (-(t*μ)) := by
    rw [mul_assoc,← Real.exp_add]
    congr 2
    ring
  change (∑ i,p i*Real.exp (t*(X i-μ))) ≤ _ at bound
  simp only [fac,←Finset.sum_mul] at bound
  norm_num at bound
  have hex : 0 < ∑ i,p i*Real.exp (t*X i) := by
    obtain ⟨i,hi⟩ : ∃ i,0<p i := by
      by_contra! hh
      have hz (i) : p i=0 := le_antisymm (hh i) (hp i)
      simp [hz] at h1
    exact Finset.sum_pos' (fun i _ => mul_nonneg (hp i) (Real.exp_pos _).le) ⟨i,Finset.mem_univ _,mul_pos hi (Real.exp_pos _)⟩
  change Real.log _ ≤ t*μ+t^2/8
  have hh := Real.log_le_log (mul_pos hex (Real.exp_pos _)) bound
  rw [Real.log_mul hex.ne' (Real.exp_pos _).ne',Real.log_exp,Real.log_exp] at hh
  linarith
theorem hoeffding_unit_cgf_ok : HedgeRegretDag.Specs.HoeffdingUnitLossCgfEighthWitnessSpec := by
  intro N p X η hη hp hs
  simpa using boundedCGF p X (-η) (fun i => (hp i).1) (fun i => (hp i).2) hs

end HedgeRegretDag.HoeffdingUnitLossCgfEighthWitness
