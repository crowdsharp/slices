import Mathlib.Tactic.NormNum
import Mathlib.Probability.Moments.SubGaussian
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.MeasurableSpace.Instances
import Mathlib.Tactic.Ring

set_option maxHeartbeats 400000

section
open MeasureTheory ProbabilityTheory

private noncomputable def finiteWeightedMeasure {n : ℕ} (p : Fin n → ℝ) : Measure (Fin n) :=
  Measure.sum fun i => ENNReal.ofReal (p i) • Measure.dirac i

private theorem finiteWeightedMeasure_prob {n : ℕ} (p : Fin n → ℝ) (hp : ∀ i, 0 ≤ p i)
    (hps : (∑ i, p i) = 1) : IsProbabilityMeasure (finiteWeightedMeasure p) := by
  constructor
  rw [finiteWeightedMeasure, Measure.sum_apply _ MeasurableSet.univ, tsum_fintype]
  simp only [smul_apply, Measure.dirac_apply_of_mem (Set.mem_univ _), smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => hp i), hps, ENNReal.ofReal_one]

private theorem finiteWeightedMeasure_integral {n : ℕ} (p f : Fin n → ℝ) (hp : ∀ i, 0 ≤ p i) :
    ∫ i, f i ∂finiteWeightedMeasure p = ∑ i, p i * f i := by
  rw [finiteWeightedMeasure, integral_sum_dirac (fun _ => ENNReal.ofReal_ne_top), tsum_fintype]
  simp only [ENNReal.toReal_ofReal (hp _), smul_eq_mul]

private theorem finite_hoeffding_exp {n : ℕ} (x p : Fin n → ℝ) (a b lam : ℝ)
    (hab : a ≤ b) (hp : ∀ i, 0 ≤ p i) (hps : (∑ i, p i) = 1)
    (hx : ∀ i, a ≤ x i ∧ x i ≤ b) (hm : (∑ i, p i * x i) = 0) :
    (∑ i, p i * Real.exp (lam * x i)) ≤ Real.exp ((1/8 : ℝ)*lam^2*(b-a)^2) := by
  letI := finiteWeightedMeasure_prob p hp hps
  have hmeas : AEMeasurable x (finiteWeightedMeasure p) := (measurable_of_countable x).aemeasurable
  have hbd : ∀ᵐ i ∂finiteWeightedMeasure p, x i ∈ Set.Icc a b := Filter.Eventually.of_forall hx
  have hmean : ∫ i, x i ∂finiteWeightedMeasure p = 0 := (finiteWeightedMeasure_integral p x hp).trans hm
  have h := (hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero hmeas hbd hmean).mgf_le lam
  rw [mgf, finiteWeightedMeasure_integral p _ hp] at h
  have hnorm : (↑‖b - a‖₊ : ℝ) = b-a := by
    simp only [coe_nnNorm, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hab)]
  rw [NNReal.coe_pow, NNReal.coe_div, hnorm] at h
  rw [show ((1/8 : ℝ)*lam^2*(b-a)^2) = ((b-a)/(2:ℝ))^2*lam^2/2 by ring]
  simpa only [NNReal.coe_ofNat] using h

end

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under ho/b50-hoeffding-lemma-const/ (exclude .lake/) -/


namespace SharpBounds

/-- Airtight Mathlib-bound spec for Hoeffding's Lemma (finite discrete distributions):
    if `x_i ∈ [a, b]`, `p_i ≥ 0`, `∑ p_i = 1`, `∑ p_i x_i = 0`, then `∑ p_i exp(λ x_i) ≤ exp(C λ² (b - a)²)` (sharp `C = 1/8`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ (n : ℕ) (x p : Fin n → ℝ) (a b lam : ℝ),
    a ≤ b → (∀ i, 0 ≤ p i) → (∑ i : Fin n, p i) = 1 →
    (∀ i, a ≤ x i ∧ x i ≤ b) → (∑ i : Fin n, p i * x i) = 0 →
    (∑ i : Fin n, p i * Real.exp (lam * x i)) ≤ Real.exp (C * lam ^ 2 * (b - a) ^ 2)

theorem target_bound : target_pred (1/8) := by
  intro n x p a b lam
  exact finite_hoeffding_exp x p a b lam

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
