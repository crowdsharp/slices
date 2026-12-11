import Mathlib.Probability.Moments.SubGaussian
import Mathlib.Probability.ProbabilityMassFunction.Integrals
import Mathlib.Probability.ProbabilityMassFunction.Constructions

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Hoeffding [0, 1] Cumulant Generating Function η²/8 Inequality (`lemma-hoeffding-bounded-cgf`): Standalone Hoeffding CGF inequality on [0, 1] with sharp variance constant 1/8, directly powering Hedge, Azuma, and McDiarmid. -/
def lemma_hoeffding_bounded_cgf_spec : Prop :=
  ∀ (N : ℕ) (p ℓ : Fin N → ℝ) (η : ℝ),
    1 ≤ N → 0 < η →
    (∀ i : Fin N, 0 ≤ p i ∧ 0 ≤ ℓ i ∧ ℓ i ≤ 1) →
    (∑ i : Fin N, p i = 1) →
    Real.log (∑ i : Fin N, p i * Real.exp (-η * ℓ i)) ≤ -η * (∑ i : Fin N, p i * ℓ i) + (η ^ 2) / 8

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

theorem target_lemma : lemma_hoeffding_bounded_cgf_spec := by
  intro N p X η hN hη hp hs
  simpa using boundedCGF p X (-η) (fun i => (hp i).1) (fun i => (hp i).2) hs

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
