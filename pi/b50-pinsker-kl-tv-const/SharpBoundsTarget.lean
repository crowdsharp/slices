import Mathlib.Tactic.NormNum
import Mathlib.Probability.Moments.SubGaussian
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.MeasurableSpace.Instances
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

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

private theorem finite_gibbs_nonneg {n : ℕ} (p q : Fin n → ℝ)
    (hp : ∀ i, 0 < p i) (hq : ∀ i, 0 < q i)
    (hpsum : (∑ i, p i) = 1) (hqsum : (∑ i, q i) = 1) :
    0 ≤ ∑ i, p i*Real.log (p i/q i) := by
  have h (i : Fin n) : p i - q i ≤ p i * Real.log (p i / q i) := by
    have hlog := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos (hq i) (hp i))) (hp i).le
    rw [mul_sub, mul_one, mul_div_cancel₀ (q i) (hp i).ne'] at hlog
    rw [Real.log_div (hq i).ne' (hp i).ne'] at hlog
    rw [Real.log_div (hp i).ne' (hq i).ne']
    linarith
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun i _ => h i)
  simpa only [Finset.sum_sub_distrib, hpsum, hqsum, sub_self] using hs

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under pi/b50-pinsker-kl-tv-const/ (exclude .lake/) -/


namespace SharpBounds

/-- Airtight Mathlib-bound spec for Pinsker's Inequality (finite distributions):
    `((1/2) ∑ |p_i - q_i|)² ≤ C · ∑ p_i log(p_i / q_i)` (sharp `C = 1/2`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ (n : ℕ) (p q : Fin n → ℝ),
    (∀ i, 0 < p i) → (∀ i, 0 < q i) →
    (∑ i : Fin n, p i) = 1 → (∑ i : Fin n, q i) = 1 →
    ((∑ i : Fin n, |p i - q i|) / 2) ^ 2 ≤ C * ∑ i : Fin n, p i * Real.log (p i / q i)

theorem target_bound : target_pred (1/2) := by
  classical
  intro n p q hp hq hps hqs
  let ind : Fin n → ℝ := fun i => if q i ≤ p i then 1 else 0
  let δ := (∑ i : Fin n, |p i-q i|)/2
  let c := ∑ i : Fin n, q i*ind i
  let z : Fin n → ℝ := fun i => ind i-c
  let t := 4*δ
  let M := ∑ i : Fin n, q i*Real.exp (t*z i)
  have hz (i : Fin n) : -c ≤ z i ∧ z i ≤ 1-c := by
    dsimp only [z, ind]
    split_ifs <;> constructor <;> linarith
  have hqz : (∑ i : Fin n, q i*z i) = 0 := by
    simp only [z, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hqs, one_mul, c, sub_self]
  have habs (i : Fin n) : (2:ℝ)*((p i)*ind i - (q i)*ind i) = |p i-q i| + (p i-q i) := by
    dsimp only [ind]
    split_ifs with hi
    · rw [abs_of_nonneg (sub_nonneg.mpr hi)]
      ring
    · rw [abs_of_neg (sub_neg.mpr (lt_of_not_ge hi))]
      ring
  have hgap :
      (∑ i : Fin n, (2:ℝ)*(p i*ind i-q i*ind i)) =
        ∑ i : Fin n, (|p i-q i|+(p i-q i)) :=
    Finset.sum_congr rfl (fun i _ => habs i)
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    Finset.sum_sub_distrib, hps, hqs, sub_self, add_zero] at hgap
  have hpz : (∑ i : Fin n, p i*z i) = δ := by
    simp only [z, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hps, one_mul]
    dsimp only [c, δ]
    linarith
  have hbound : M ≤ Real.exp (2*δ^2) := by
    have H := finite_hoeffding_exp z q (-c) (1-c) t (by linarith)
      (fun i => (hq i).le) hqs hz hqz
    change M ≤ _ at H
    convert H using 2 <;> dsimp only [t] <;> ring
  have hM : 0 < M := by
    have hne : Finset.univ.Nonempty (α := Fin n) := by
      rw [Finset.nonempty_iff_ne_empty]
      intro h
      rw [h, Finset.sum_empty] at hqs
      norm_num at hqs
    exact Finset.sum_pos (fun i _ => mul_pos (hq i) (Real.exp_pos _)) hne
  have hlogM : Real.log M ≤ 2*δ^2 := (Real.log_le_iff_le_exp hM).2 hbound
  let r : Fin n → ℝ := fun i => q i*Real.exp (t*z i)/M
  have hr (i : Fin n) : 0 < r i := div_pos (mul_pos (hq i) (Real.exp_pos _)) hM
  have hrs : (∑ i : Fin n, r i) = 1 := by
    dsimp only [r]
    rw [← Finset.sum_div, show (∑ i : Fin n, q i*Real.exp (t*z i)) = M from rfl,
      div_self hM.ne']
  have hg := finite_gibbs_nonneg p r hp hr hps hrs
  have heq (i : Fin n) :
      p i*Real.log (p i/r i) =
        p i*Real.log (p i/q i) - t*(p i*z i) + (Real.log M)*p i := by
    rw [Real.log_div (hp i).ne' (hr i).ne', Real.log_div (hp i).ne' (hq i).ne']
    dsimp only [r]
    rw [Real.log_div (mul_ne_zero (hq i).ne' (Real.exp_ne_zero _)) hM.ne',
      Real.log_mul (hq i).ne' (Real.exp_ne_zero _), Real.log_exp]
    ring
  simp_rw [heq] at hg
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    hps, mul_one, hpz] at hg
  change δ^2 ≤ _
  dsimp only [t] at hg
  nlinarith

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
