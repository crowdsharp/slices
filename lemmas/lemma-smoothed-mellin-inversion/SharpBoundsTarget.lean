import Mathlib.Analysis.Fourier.FourierTransformDeriv
import Mathlib.Analysis.MellinInversion

open scoped FourierTransform

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lemmas/lemma-smoothed-mellin-inversion/ -/



namespace CrowdSharp.Lemmas

/-- Smooth Mellin transform rapid vertical decay for a C² compactly supported weight on (0, ∞). -/
def smoothed_mellin_decay_spec : Prop :=
  ∀ (w : ℝ → ℝ) (a b c : ℝ),
    0 < a → a < b →
    ContDiffOn ℝ 2 w (Set.Ioi 0) →
    (∀ u, u ∉ Set.Icc a b → w u = 0) →
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, t ≠ 0 →
      ‖∫ u in Set.Icc a b, (w u : ℂ) * (u : ℂ) ^ (Complex.mk (c - 1) t)‖ ≤ C / (1 + t ^ 2)

theorem target_lemma : smoothed_mellin_decay_spec := by
  intro w a b c ha hab hw hwzero
  let g (u : ℝ) : ℂ := Real.exp (-c * u) • (w (Real.exp (-u)) : ℂ)
  have hfun : ContDiff ℝ 2 (fun u : ℝ => w (Real.exp (-u))) :=
    hw.comp_contDiff (by fun_prop) (fun u => Real.exp_pos (-u))
  have hg : ContDiff ℝ 2 g := by
    exact (show ContDiff ℝ 2 (fun u : ℝ => Real.exp (-c * u)) by fun_prop).smul
      (Complex.ofRealCLM.contDiff.comp hfun)
  have hgs : HasCompactSupport g := by
    apply HasCompactSupport.of_support_subset_isCompact (K := Set.Icc (-Real.log b) (-Real.log a))
      isCompact_Icc
    intro u hu
    have hm : Real.exp (-u) ∈ Set.Icc a b := by
      by_contra h
      exact hu (by simp only [g, hwzero _ h, Complex.ofReal_zero, smul_zero])
    have hb : 0 < b := ha.trans hab
    have hl : Real.log a ≤ -u := by
      rw [← Real.exp_le_exp, Real.exp_log ha]
      exact hm.1
    have hr : -u ≤ Real.log b := by
      rw [← Real.exp_le_exp, Real.exp_log hb]
      exact hm.2
    exact ⟨by linarith only [hr], by linarith only [hl]⟩
  have hs (k : ℕ) : HasCompactSupport (iteratedDeriv k g) := by
    induction k with
    | zero => simpa only [iteratedDeriv_zero] using hgs
    | succ k ih => rw [iteratedDeriv_succ]; exact ih.deriv
  have hint (k : ℕ) (hk : k ≤ 2) : MeasureTheory.Integrable (iteratedDeriv k g) :=
    (hg.continuous_iteratedDeriv k (by exact_mod_cast hk)).integrable_of_hasCompactSupport (hs k)
  let D : ℝ := (∫ v, ‖g v‖) + (4 * Real.pi ^ 2)⁻¹ * ∫ v, ‖iteratedDeriv 2 g v‖
  let K : ℝ := 2 * Real.pi
  have hK : 0 < K := mul_pos (by norm_num) Real.pi_pos
  have hD : 0 ≤ D := add_nonneg (MeasureTheory.integral_nonneg (fun _ => norm_nonneg _))
    (mul_nonneg (by positivity) (MeasureTheory.integral_nonneg (fun _ => norm_nonneg _)))
  refine ⟨(1 + K ^ 2) * D, mul_nonneg (by positivity) hD, ?_⟩
  intro t _
  have hphase : (⟨c, t⟩ : ℂ) - 1 = Complex.mk (c - 1) t := by
    apply Complex.ext <;> simp
  have heq : (∫ u in Set.Icc a b, (w u : ℂ) * (u : ℂ) ^ (Complex.mk (c - 1) t)) =
      mellin (fun u : ℝ => (w u : ℂ)) (Complex.mk c t) := by
    simp only [mellin, hphase, smul_eq_mul]
    rw [MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun u hu => by rw [hwzero u hu, Complex.ofReal_zero, zero_mul])]
    rw [MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun u hu => by
        have hout : u ∉ Set.Icc a b := fun hc => hu (ha.trans_le hc.1)
        rw [hwzero u hout, Complex.ofReal_zero, mul_zero])]
    simp only [mul_comm]
  rw [heq, mellin_eq_fourier]
  change ‖𝓕 g (t / K)‖ ≤ (1 + K ^ 2) * D / (1 + t ^ 2)
  have hfourier : (1 + (t / K) ^ 2) * ‖𝓕 g (t / K)‖ ≤ D :=
    Real.one_add_sq_mul_norm_fourier_le hg hint _
  have htsq : t ^ 2 = K ^ 2 * (t / K) ^ 2 := by
    rw [← mul_pow, mul_comm K, div_mul_cancel₀ _ hK.ne']
  have hfac : 1 + t ^ 2 ≤ (1 + K ^ 2) * (1 + (t / K) ^ 2) := by
    rw [htsq]
    nlinarith only [sq_nonneg K, sq_nonneg (t / K)]
  apply (le_div_iff₀ (by positivity)).mpr
  rw [mul_comm]
  calc
    _ ≤ ((1 + K ^ 2) * (1 + (t / K) ^ 2)) * ‖𝓕 g (t / K)‖ :=
      mul_le_mul_of_nonneg_right hfac (norm_nonneg _)
    _ = (1 + K ^ 2) * ((1 + (t / K) ^ 2) * ‖𝓕 g (t / K)‖) := mul_assoc ..
    _ ≤ _ := mul_le_mul_of_nonneg_left hfourier (by positivity)

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
