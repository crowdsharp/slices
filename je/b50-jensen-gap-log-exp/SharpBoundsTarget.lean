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
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under je/b50-jensen-gap-log-exp/ (exclude .lake/) -/


namespace SharpBounds

/-- Airtight Mathlib-bound spec for Sharp Log-Sum-Exp Jensen Gap:
    for `x_i ∈ [a, b]`, `log(∑ p_i exp(x_i)) - ∑ p_i x_i ≤ C · (b - a)²` (sharp `C = 1/8`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ (n : ℕ) (x p : Fin n → ℝ) (a b : ℝ),
    a ≤ b → (∀ i, 0 ≤ p i) → (∑ i : Fin n, p i) = 1 →
    (∀ i, a ≤ x i ∧ x i ≤ b) →
    Real.log (∑ i : Fin n, p i * Real.exp (x i)) - (∑ i : Fin n, p i * x i) ≤ C * (b - a) ^ 2

theorem target_bound : target_pred (1/8) := by
  intro n x p a b hab hp hps hx
  let m := ∑ i : Fin n, p i*x i
  let S := ∑ i : Fin n, p i*Real.exp (x i)
  have hym : (∑ i : Fin n, p i*(x i-m)) = 0 := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hps, one_mul, m, sub_self]
  have h := finite_hoeffding_exp (fun i => x i - m) p (a-m) (b-m) 1
    (sub_le_sub_right hab _) hp hps (fun i => ⟨sub_le_sub_right (hx i).1 _,sub_le_sub_right (hx i).2 _⟩) hym
  have hshift : (∑ i : Fin n, p i * Real.exp (1*(x i-m))) = S*Real.exp (-m) := by
    simp only [one_mul, sub_eq_add_neg, Real.exp_add, ← mul_assoc, ← Finset.sum_mul, S]
  rw [hshift, one_pow, mul_one, sub_sub_sub_cancel_right] at h
  have hS : 0 < S := by
    have hmin : Real.exp a ≤ S := by
      have hsum := Finset.sum_le_sum (s := Finset.univ)
        (fun i _ => mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (hx i).1) (hp i))
      simpa only [← Finset.sum_mul, hps, one_mul, S] using hsum
    exact (Real.exp_pos _).trans_le hmin
  change Real.log S - m ≤ (1/8 : ℝ)*(b-a)^2
  rw [sub_le_iff_le_add, Real.log_le_iff_le_exp hS, Real.exp_add]
  have hc := mul_le_mul_of_nonneg_right h (Real.exp_nonneg m)
  rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one] at hc
  exact hc

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
