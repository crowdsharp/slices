import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Linarith.Frontend
import Mathlib.Tactic.NormNum.Ineq
import Mathlib.Tactic.Ring.RingNF

set_option maxHeartbeats 400000

/- CrowdSharp 2D Pareto Frontier Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: CrowdSharp.Pareto.pareto_pred (c1 c2 : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_point : pareto_pred (<x_exact>) (<y_exact>) := ... inside `namespace CrowdSharp.Pareto` (standard axioms only)
   Submit Proof:     POST /api/pareto/submit (JSON `slug`: `par-b71-blaschke-vs-cayley`) -/



namespace CrowdSharp.Pareto

/-- 2D Pareto Frontier Specification: Conformal Disk Ceiling Frontier: Blaschke c₁ vs. Cayley c₂ -/
noncomputable def pareto_pred (c1 c2 : ℝ) : Prop :=
  0 < c1 ∧ 0 < c2 ∧
  (∀ a z : ℂ, ‖a‖ < 1 → ‖z‖ ≤ 1 → ‖(z - a) / (1 - starRingEnd ℂ a * z)‖ ≤ c1) ∧
  (∀ z : ℂ, 0 < z.im → ‖(z - Complex.I) / (z + Complex.I)‖ ≤ c2)

theorem target_point : pareto_pred (1) (1) := by
  refine ⟨by norm_num, by norm_num, ?_, ?_⟩
  · intro a z ha hz
    have hnorm : ‖starRingEnd ℂ a * z‖ < 1 := by
      rw [norm_mul, Complex.norm_conj]
      exact (mul_le_of_le_one_right (norm_nonneg a) hz).trans_lt ha
    have hden : 0 < ‖1 - starRingEnd ℂ a * z‖ := by
      apply norm_pos_iff.mpr
      intro heq
      have he := sub_eq_zero.mp heq
      rw [← he, norm_one] at hnorm
      exact lt_irrefl _ hnorm
    have hsqua : 0 ≤ 1 - Complex.normSq a := by
      rw [Complex.normSq_eq_norm_sq]
      exact sub_nonneg.mpr (by simpa only [one_pow] using (sq_le_sq₀ (norm_nonneg a) zero_le_one).mpr ha.le)
    have hsqz : 0 ≤ 1 - Complex.normSq z := by
      rw [Complex.normSq_eq_norm_sq]
      exact sub_nonneg.mpr (by simpa only [one_pow] using (sq_le_sq₀ (norm_nonneg z) zero_le_one).mpr hz)
    have hid : Complex.normSq (1 - starRingEnd ℂ a * z) - Complex.normSq (z - a) =
        (1 - Complex.normSq a) * (1 - Complex.normSq z) := by
      simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
        Complex.one_re, Complex.one_im, Complex.mul_re, Complex.mul_im,
        Complex.conj_re, Complex.conj_im]
      ring
    have hle := sub_nonneg.mp (hid.symm ▸ mul_nonneg hsqua hsqz)
    rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq] at hle
    rw [norm_div, div_le_one hden]
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hle
  · intro z hz
    have hden : 0 < ‖z + Complex.I‖ := by
      apply norm_pos_iff.mpr
      intro heq
      have he := congrArg Complex.im heq
      simp only [Complex.add_im, Complex.I_im, Complex.zero_im] at he
      linarith
    have hid : Complex.normSq (z + Complex.I) - Complex.normSq (z - Complex.I) =
        4 * z.im := by
      simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
        Complex.add_re, Complex.add_im, Complex.I_re, Complex.I_im]
      ring
    have hle := sub_nonneg.mp (hid.symm ▸ (mul_nonneg (by norm_num : (0:ℝ) ≤ 4) hz.le))
    rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq] at hle
    rw [norm_div, div_le_one hden]
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hle

end CrowdSharp.Pareto

set_option pp.fullNames true in
#print axioms CrowdSharp.Pareto.target_point
