import McdiarmidConcentrationDag.Specs
import Mathlib.Probability.Moments.SubGaussian
import Mathlib.Probability.ProbabilityMassFunction.Integrals
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open scoped Classical

namespace McdiarmidConcentrationDag.HoeffdingDiscreteCoordinateMgfWitness

open MeasureTheory ProbabilityTheory
theorem hoeffding_coord_mgf_ok : McdiarmidConcentrationDag.Specs.HoeffdingDiscreteCoordinateMgfWitnessSpec := by
  classical
  intro m q g C s hC hs hq hsum hosc
  have huniv : (Finset.univ : Finset (Fin m)).Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty.mp h, Finset.sum_empty] at hsum
    exact zero_ne_one hsum
  obtain ⟨a, _, ha⟩ := Finset.exists_min_image Finset.univ g huniv
  have hg (i : Fin m) : g i ∈ Set.Icc (g a) (g a + C) :=
    ⟨ha i (Finset.mem_univ _), by linarith only [(abs_le.mp (hosc i a)).2]⟩
  let P := PMF.ofFintype (fun i => ENNReal.ofReal (q i)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => hq i), hsum, ENNReal.ofReal_one])
  have integ (f : Fin m → ℝ) : ∫ i, f i ∂P.toMeasure = ∑ i, q i * f i := by
    rw [P.integral_eq_sum]
    simp [P, ENNReal.toReal_ofReal, hq, smul_eq_mul]
  have bound := (hasSubgaussianMGF_of_mem_Icc (μ := P.toMeasure) (X := g)
    (measurable_of_finite g).aemeasurable (Filter.Eventually.of_forall hg)).mgf_le s
  change (∫ i, Real.exp (s * (g i - ∫ j, g j ∂P.toMeasure)) ∂P.toMeasure) ≤ _ at bound
  rw [integ, integ] at bound
  simp only [add_sub_cancel_left, NNReal.coe_pow, NNReal.coe_div, coe_nnnorm, Real.norm_eq_abs,
    abs_of_nonneg hC, NNReal.coe_ofNat] at bound
  convert bound using 2 <;> ring

end McdiarmidConcentrationDag.HoeffdingDiscreteCoordinateMgfWitness
