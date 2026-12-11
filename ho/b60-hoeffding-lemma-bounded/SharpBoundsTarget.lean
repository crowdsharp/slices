import Mathlib.Probability.Distributions.Bernoulli
import Mathlib.Probability.Moments.SubGaussian
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace SharpBounds

/-- Hoeffding's lemma for Bernoulli(p) centered: `(1-p) * exp(-t*p) + p * exp(t*(1-p)) ≤ exp(C * t^2)` (`C = 1/8`). -/
def target_pred (C : ℝ) : Prop :=
  0 < C ∧ ∀ p t : ℝ, 0 ≤ p → p ≤ 1 →
    (1 - p) * Real.exp (-t * p) + p * Real.exp (t * (1 - p)) ≤ Real.exp (C * t ^ 2)

end SharpBounds

namespace SharpBounds

open MeasureTheory ProbabilityTheory

theorem target_bound : target_pred (1/8 : ℝ) := by
  refine ⟨by norm_num, ?_⟩
  intro p t hp hp'
  let pp : Set.Icc (0 : ℝ) 1 := ⟨p, hp, hp'⟩
  let μ := bernoulliMeasure (1 : ℝ) 0 pp
  let X : ℝ → ℝ := fun x => x - p
  have hm : Measurable X := by fun_prop
  have hb : ∀ᵐ x ∂μ, X x ∈ Set.Icc (-p) (1-p) := by
    rw [ae_iff]
    apply bernoulliMeasure_apply_of_notMem_of_notMem
    · exact (measurableSet_Icc.preimage hm).compl
    · simp [X]
    · simp [X]
  have hc : ∫ x, X x ∂μ = 0 := by
    rw [show μ = bernoulliMeasure (1:ℝ) 0 pp by rfl, integral_bernoulliMeasure]
    simp [X, pp, smul_eq_mul] <;> ring
  have h := (hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero hm.aemeasurable hb hc).mgf_le t
  rw [mgf, show μ = bernoulliMeasure (1:ℝ) 0 pp by rfl, integral_bernoulliMeasure] at h
  simp [X, pp, smul_eq_mul, show 1-p- -p = 1 by ring] at h
  convert h using 1 <;> ring

end SharpBounds

#print axioms SharpBounds.target_bound
