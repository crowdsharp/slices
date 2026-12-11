import Mathlib.Probability.Moments.SubGaussian
import Mathlib.Probability.ProbabilityMassFunction.Integrals
import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Mathlib.Algebra.BigOperators.Fin

open scoped Classical

namespace SharpBounds

/-- Modular Non-Mathlib Component Constant — Hoeffding [0, 1] Cumulant Generating Function Constant C · η² (`hoeffding-cgf-variance-const`):
    Exact sharp constant C = 1/8 in Hoeffding's bounded-variable CGF lemma. -/
def HoeffdingCgfVarianceConstBound (C : ℝ) : Prop :=
  ∀ (μ η : ℝ), 0 ≤ μ → μ ≤ 1 →
    Real.log ((1 - μ) + μ * Real.exp (-η)) + η * μ ≤ C * (η ^ 2)

end SharpBounds

namespace SharpBounds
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

theorem target_bound : HoeffdingCgfVarianceConstBound (1/8) := by
  intro μ η h0 h1
  let p (i : Fin 2) := if i=0 then 1-μ else μ
  let X (i : Fin 2) : ℝ := if i=0 then 0 else 1
  have hp (i) : 0≤p i := by dsimp [p]; split <;> linarith
  have hx (i) : X i ∈ Set.Icc 0 1 := by dsimp [X]; split <;> norm_num
  have ht := boundedCGF p X (-η) hp hx (by simp [p,Fin.sum_univ_two])
  simp [p,X,Fin.sum_univ_two] at ht
  linarith
end SharpBounds

#print axioms SharpBounds.target_bound
