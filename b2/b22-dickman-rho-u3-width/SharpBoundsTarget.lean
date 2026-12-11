import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.B22DickmanRhoU3WidthBound (W : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : B22DickmanRhoU3WidthBound (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/di/b22-dickman-rho-u3-width/ (exclude .lake/) -/


namespace SharpBounds

/-- Airtight Mathlib-bound spec: Dickman's value `ρ(3) = 1 - log 3 + ∫ t in 2..3, log(t - 1) / t`
    lies in `[a, b]` with `(hi : ℝ) - (lo : ℝ) ≤ W` (`ρ(3) ≈ 0.048608388`). -/
def B22DickmanRhoU3WidthBound (W : ℝ) : Prop :=
  let rho3 : ℝ := 1 - Real.log 3 + ∫ t in (2 : ℝ)..3, Real.log (t - 1) / t
  ∃ (lo hi : ℚ), (lo : ℝ) ≤ rho3 ∧ rho3 ≤ (hi : ℝ) ∧ (hi : ℝ) - (lo : ℝ) ≤ W

private noncomputable def logApprox (v : ℝ) : ℝ :=
  693147180 / 1000000000 - ∑ i ∈ Finset.range 14, (v / 2) ^ (i + 1) / (↑i + 1)

private noncomputable def reciprocalApprox (v : ℝ) : ℝ :=
  (∑ j ∈ Finset.range 10, (v / 3) ^ j) / 3

private lemma logApprox_error {v : ℝ} (hv : v ∈ Set.Icc (0 : ℝ) 1) :
    |Real.log (2 - v) - logApprox v| ≤ 1 / 16000 := by
  have h₀ : 0 ≤ v / 2 := div_nonneg hv.1 (by norm_num)
  have h₁ : v / 2 ≤ 1 / 2 := by linarith only [hv.2]
  have hx : |v / 2| < 1 := by rw [abs_of_nonneg h₀]; linarith only [h₁]
  have ht := Real.abs_log_sub_add_sum_range_le hx 14
  rw [abs_of_nonneg h₀] at ht
  have hb : |(∑ i ∈ Finset.range 14, (v / 2) ^ (i + 1) / (↑i + 1)) +
      Real.log (1 - v / 2)| ≤ 1 / 16384 := by
    refine ht.trans ?_
    calc
      _ ≤ (1 / 2 : ℝ) ^ (14 + 1) / (1 / 2) := by
        have hden : 1 / 2 ≤ 1 - v / 2 := by linarith only [h₁]
        exact div_le_div₀ (by positivity) (pow_le_pow_left₀ h₀ h₁ _) (by norm_num) hden
      _ = _ := by norm_num
  have hc : |Real.log 2 - (693147180 / 1000000000 : ℝ)| ≤ 1 / 1000000000 := by
    rw [abs_le]
    constructor
    · linarith only [Real.log_two_gt_d9]
    · linarith only [Real.log_two_lt_d9]
  have hlog : Real.log (2 - v) = Real.log 2 + Real.log (1 - v / 2) := by
    rw [← Real.log_mul (by norm_num) (by linarith only [h₁] : 1 - v / 2 ≠ 0)]
    congr 1
    ring
  rw [hlog, logApprox]
  have he :
      Real.log 2 + Real.log (1 - v / 2) -
        (693147180 / 1000000000 - ∑ i ∈ Finset.range 14, (v / 2) ^ (i + 1) / (↑i + 1)) =
      ((∑ i ∈ Finset.range 14, (v / 2) ^ (i + 1) / (↑i + 1)) + Real.log (1 - v / 2)) +
        (Real.log 2 - 693147180 / 1000000000) := by ring
  rw [he]
  exact (abs_add_le ..).trans ((add_le_add hb hc).trans (by norm_num))

private lemma reciprocalApprox_error {v : ℝ} (hv : v ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ reciprocalApprox v ∧ reciprocalApprox v ≤ 1 / 2 ∧
    |(3 - v)⁻¹ - reciprocalApprox v| ≤ 1 / 100000 := by
  have h₀ : 0 ≤ v / 3 := div_nonneg hv.1 (by norm_num)
  have h₁ : v / 3 ≤ 1 / 3 := by linarith only [hv.2]
  have hp : 0 < 3 - v := by linarith only [hv.2]
  have hid : reciprocalApprox v * (3 - v) = 1 - (v / 3) ^ (10 : ℕ) := by
    unfold reciprocalApprox
    convert geom_sum_mul_neg (v / 3) 10 using 1
    ring
  have he : (3 - v)⁻¹ - reciprocalApprox v = (v / 3) ^ (10 : ℕ) / (3 - v) := by
    apply (eq_div_iff hp.ne').mpr
    rw [sub_mul, inv_mul_cancel₀ hp.ne', hid]
    ring
  have hnon : 0 ≤ reciprocalApprox v := by
    exact div_nonneg (Finset.sum_nonneg (fun j _ => pow_nonneg h₀ _)) (by norm_num)
  have hz : 0 ≤ (3 - v)⁻¹ - reciprocalApprox v := by rw [he]; positivity
  have hi : (3 - v)⁻¹ ≤ 1 / 2 := by
    rw [← one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith only [hv.2])
  refine ⟨hnon, (sub_nonneg.mp hz).trans hi, ?_⟩
  rw [abs_of_nonneg hz, he]
  exact (div_le_div₀ (by positivity) (pow_le_pow_left₀ h₀ h₁ _) (by norm_num)
    (by linarith only [hv.2] : 2 ≤ 3 - v)).trans (by norm_num)

private lemma integrand_error {v : ℝ} (hv : v ∈ Set.Icc (0 : ℝ) 1) :
    |Real.log (2 - v) / (3 - v) - logApprox v * reciprocalApprox v| ≤ 1 / 20000 := by
  obtain ⟨hq, hq', heq⟩ := reciprocalApprox_error hv
  have hel := logApprox_error hv
  have hl : 0 ≤ Real.log (2 - v) := Real.log_nonneg (by linarith only [hv.2])
  have hl' : Real.log (2 - v) ≤ 1 :=
    (Real.log_le_log (by linarith only [hv.2]) (by linarith only [hv.1])).trans
      (by linarith only [Real.log_two_lt_d9] : Real.log 2 ≤ 1)
  rw [div_eq_mul_inv, show Real.log (2 - v) * (3 - v)⁻¹ - logApprox v * reciprocalApprox v =
      Real.log (2 - v) * ((3 - v)⁻¹ - reciprocalApprox v) +
      (Real.log (2 - v) - logApprox v) * reciprocalApprox v by ring]
  apply (abs_add_le ..).trans
  rw [abs_mul, abs_mul, abs_of_nonneg hl, abs_of_nonneg hq]
  exact (add_le_add (mul_le_mul hl' heq (abs_nonneg _) (by norm_num))
    (mul_le_mul hel hq' hq (by norm_num))).trans (by norm_num)

private lemma intMonomial (q : ℝ) (n : ℕ) :
    (∫ v in (0 : ℝ)..1, q * v ^ n) = q / (↑n + 1) := by
  rw [intervalIntegral.integral_const_mul, integral_pow]
  simp only [one_pow, zero_pow (Nat.succ_ne_zero n), sub_zero, div_eq_mul_inv, one_mul]

private lemma intMonomials {ι : Type*} (s : Finset ι) (q : ι → ℝ) (n : ι → ℕ) :
    (∫ v in (0 : ℝ)..1, ∑ i ∈ s, q i * v ^ n i) = ∑ i ∈ s, q i / (↑(n i) + 1) := by
  rw [intervalIntegral.integral_finsetSum (fun i _ =>
    (by fun_prop : Continuous (fun v : ℝ => q i * v ^ n i)).intervalIntegrable _ _)]
  exact Finset.sum_congr rfl (fun i _ => intMonomial (q i) (n i))

private lemma approximant_integral :
    (∫ v in (0 : ℝ)..1, logApprox v * reciprocalApprox v) =
      1787350298477773207123027 / 12140615467588608000000000 := by
  let a (i : ℕ) : ℝ := 1 / (2 ^ (i + 1) * (↑i + 1))
  let b (j : ℕ) : ℝ := 1 / 3 ^ (j + 1)
  have h (v : ℝ) : logApprox v * reciprocalApprox v =
      (∑ j ∈ Finset.range 10, ((693147180 / 1000000000 : ℝ) * b j) * v ^ j) -
      ∑ i ∈ Finset.range 14, ∑ j ∈ Finset.range 10, (a i * b j) * v ^ (i + 1 + j) := by
    unfold logApprox reciprocalApprox
    rw [Finset.sum_div, sub_mul, Finset.mul_sum, Finset.sum_mul]
    congr 1
    · apply Finset.sum_congr rfl
      intro j _
      rw [div_pow]
      dsimp only [b]
      rw [pow_succ (3 : ℝ) j]
      ring
    · apply Finset.sum_congr rfl
      intro i _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [div_pow, div_pow, pow_add v (i + 1) j]
      dsimp only [a, b]
      rw [pow_succ (3 : ℝ) j]
      field_simp <;> ring
  have hInt (q : ℝ) (n : ℕ) : IntervalIntegrable (fun v : ℝ => q * v ^ n)
      MeasureTheory.volume 0 1 := (by fun_prop : Continuous _).intervalIntegrable _ _
  simp_rw [h]
  rw [intervalIntegral.integral_sub
    ((continuous_finsetSum _ (fun _ _ => by fun_prop)).intervalIntegrable _ _)
    ((continuous_finsetSum _ (fun _ _ => continuous_finsetSum _ (fun _ _ => by fun_prop))).intervalIntegrable _ _)]
  have hNested := intervalIntegral.integral_finsetSum (μ := MeasureTheory.volume) (a := 0) (b := 1)
    (s := Finset.range 14)
    (f := fun i v => ∑ j ∈ Finset.range 10, (a i * b j) * v ^ (i + 1 + j))
    (fun i _ => (show Continuous (fun v : ℝ => ∑ j ∈ Finset.range 10,
      (a i * b j) * v ^ (i + 1 + j)) from continuous_finsetSum _ (fun _ _ => by fun_prop)).intervalIntegrable 0 1)
  rw [hNested]
  simp_rw [intMonomials]
  norm_num [a, b, Finset.sum_range_succ]

theorem target_bound : B22DickmanRhoU3WidthBound (11/100000) := by
  let f (v : ℝ) := Real.log (2 - v) / (3 - v)
  let g (v : ℝ) := logApprox v * reciprocalApprox v
  have hf : ContinuousOn f (Set.uIcc 0 1) := by
    rw [Set.uIcc_of_le (by norm_num)]
    refine ContinuousOn.div (f := fun v : ℝ => Real.log (2 - v))
      (g := fun v : ℝ => 3 - v) ?_ ?_ ?_
    · exact (by fun_prop : Continuous (fun v : ℝ => 2 - v)).continuousOn.log
        (fun v hv => by linarith only [hv.2])
    · exact (by fun_prop : Continuous (fun v : ℝ => 3 - v)).continuousOn
    · intro v hv
      linarith only [hv.2]
  have hg : Continuous g := by
    unfold g logApprox reciprocalApprox
    fun_prop
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
      (f := fun v => f v - g v) (C := 1 / 20000) (fun v hv => by
      rw [Set.uIoc_of_le (by norm_num)] at hv
      exact integrand_error ⟨hv.1.le, hv.2⟩)
  rw [intervalIntegral.integral_sub hf.intervalIntegrable (hg.intervalIntegrable _ _), Real.norm_eq_abs] at h
  change |(∫ v in (0 : ℝ)..1, f v) - (∫ v in (0 : ℝ)..1, logApprox v * reciprocalApprox v)| ≤ _ at h
  rw [approximant_integral] at h
  have hsub : (∫ t in (2 : ℝ)..3, Real.log (t - 1) / t) = ∫ v in (0 : ℝ)..1, f v := by
    have he : (∫ t in (2 : ℝ)..3, f (3 - t)) = ∫ v in (0 : ℝ)..1, f v := by
      simpa only [show (3 : ℝ) - 3 = 0 by norm_num, show (3 : ℝ) - 2 = 1 by norm_num] using
        intervalIntegral.integral_comp_sub_left f (a := (2 : ℝ)) (b := 3) 3
    rw [← he]
    apply intervalIntegral.integral_congr
    intro t _
    change Real.log (t - 1) / t = Real.log (2 - (3 - t)) / (3 - (3 - t))
    rw [show 2 - (3 - t) = t - 1 by ring, show 3 - (3 - t) = t by ring]
  refine ⟨4855 / 100000, 4866 / 100000, ?_, ?_, ?_⟩
  · rw [hsub]
    push_cast
    have hl := (abs_le.mp h).1
    linarith only [hl, Real.log_three_lt_d9]
  · rw [hsub]
    push_cast
    have hu := (abs_le.mp h).2
    linarith only [hu, Real.log_three_gt_d9]
  · norm_num

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
