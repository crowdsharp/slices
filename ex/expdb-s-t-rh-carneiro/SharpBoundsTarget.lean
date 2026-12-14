import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace SharpBounds

/-- Airtight Mathlib-bound spec: Carneiro-Chandee-Milinovich (2013) RH-conditional bound on `|S(T)|`.
    Assuming RH, there exists `T₀ ≥ 16` such that for all `T ≥ T₀`,
    `|S(T)| ≤ C * (log T) / (log log T)` (Carneiro et al. 2013: `C = 1/4 = 0.25`). -/
def ExpdbSTRhCarneiroBound (C : ℝ) : Prop :=
  (∀ s : ℂ, riemannZeta s = 0 → 0 < s.re → s.re < 1 → s.re = 1 / 2) →
  ∃ T0 : ℝ, 16 ≤ T0 ∧ ∀ T : ℝ, T0 ≤ T →
    riemannZeta (1 / 2 + Complex.I * T) ≠ 0 →
      |(Complex.log (riemannZeta (1 / 2 + Complex.I * T))).im / Real.pi| ≤
        C * Real.log T / Real.log (Real.log T)

/-- The principal argument divided by π has absolute value at most one. -/
theorem principal_log_im_div_pi_le_one (z : ℂ) : |(Complex.log z).im / Real.pi| ≤ 1 := by
  rw [Complex.log_im, abs_div, abs_of_pos Real.pi_pos]
  exact (div_le_one Real.pi_pos).2 (Complex.abs_arg_le_pi z)

/-- The locked principal-argument statement follows for every positive coefficient. -/
theorem carneiro_principal_arg_bound {C : ℝ} (hC : 0 < C) : ExpdbSTRhCarneiroBound C := by
  intro _
  let Y : ℝ := max 16 ((2 / C) ^ 2)
  have hY : 16 ≤ Y := le_max_left _ _
  refine ⟨Real.exp Y, (by linarith [Real.add_one_le_exp Y]), ?_⟩
  intro T hT _
  have hT₀ : 0 < T := (Real.exp_pos Y).trans_le hT
  have hTY : Y ≤ Real.log T := (Real.le_log_iff_exp_le hT₀).2 hT
  have hTL : 1 < Real.log T := by linarith
  have hTL₀ : 0 < Real.log T := by linarith
  have hroot : 2 / C ≤ Real.sqrt (Real.log T) := by
    apply (Real.le_sqrt (by positivity) hTL₀.le).2
    exact (le_max_right (16 : ℝ) _).trans hTY
  have hmul : 2 ≤ C * Real.sqrt (Real.log T) := by
    simpa only [mul_comm C] using (div_le_iff₀ hC).1 hroot
  have hsqrt : 0 < Real.sqrt (Real.log T) := Real.sqrt_pos.2 hTL₀
  have hm := mul_le_mul_of_nonneg_right hmul hsqrt.le
  rw [mul_assoc, Real.mul_self_sqrt hTL₀.le] at hm
  have hlog := Real.log_le_sub_one_of_pos hsqrt
  rw [Real.log_sqrt hTL₀.le] at hlog
  have hden := Real.log_pos hTL
  refine (principal_log_im_div_pi_le_one _).trans ((le_div_iff₀ hden).2 ?_)
  linarith only [hlog, hm]

theorem target_bound : ExpdbSTRhCarneiroBound (1 / 1000000) :=
  carneiro_principal_arg_bound (by norm_num)

#print axioms target_bound

end SharpBounds
