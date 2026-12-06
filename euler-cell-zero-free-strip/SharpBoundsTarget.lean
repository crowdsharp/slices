import Mathlib
import V6AdaptivePerron

namespace SharpBounds

def ZetaZeroFreeConstant (C : ℝ) : Prop :=
  0 < C ∧ ∀ s : ℂ, Real.exp 2 ≤ |s.im| →
    1 - 1 / (C * Real.log |s.im|) ≤ s.re → riemannZeta s ≠ 0

end SharpBounds

namespace SharpBounds

open JacobsthalFormal.V6Transfer
open JacobsthalFormal.V6Transfer.EnvelopeTransfer

theorem target_bound : ZetaZeroFreeConstant 67000 := by
  refine ⟨by norm_num, ?_⟩
  intro s hHeight hStrip
  have hIm : 0 < |s.im| := (Real.exp_pos _).trans_le hHeight
  have hs : s ≠ 1 := by
    intro heq
    simpa [heq] using hIm
  have hLog : 2 ≤ Real.log |s.im| := by
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos 2) hHeight
  have hEnvelope : adaptiveEnvelope s.im ≤ bAdaptive * Real.log |s.im| := by
    apply le_trans (adaptiveEnvelope_mono_abs (t := Real.exp (Real.log |s.im|)) ?_)
      (adaptiveEnvelope_exp_le hLog)
    simp only [Real.exp_log hIm, abs_abs, le_refl]
  have hBudget : zetaLocalErrorBudgetSharp s.im ≤ 67 * Real.log |s.im| := by
    calc
      zetaLocalErrorBudgetSharp s.im ≤
          1 + zetaLocalRemainderCoefficientSharp * (bAdaptive * Real.log |s.im|) :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left hEnvelope
          zetaLocalRemainderCoefficientSharp_pos.le)
      _ ≤ cAdaptive * Real.log |s.im| := by
        change _ ≤ (1 + zetaLocalRemainderCoefficientSharp * bAdaptive) * _
        nlinarith only [hLog]
      _ ≤ 67 * Real.log |s.im| :=
        mul_le_mul_of_nonneg_right cAdaptive_upper_precise (by linarith)
  have hDenom : 0 < 1000 * zetaLocalErrorBudgetSharp s.im :=
    mul_pos (by norm_num) (zero_lt_one.trans_le (zetaLocalErrorBudgetSharp_ge_one s.im))
  have hWidth : 1 / (67000 * Real.log |s.im|) ≤ zetaZeroFreeWidthSharp s.im := by
    unfold zetaZeroFreeWidthSharp
    apply one_div_le_one_div_of_le hDenom
    linarith only [hBudget]
  exact zeta_ne_zero_explicit_strip_sharp hs ((sub_le_sub_left hWidth 1).trans hStrip)

end SharpBounds

#print axioms SharpBounds.target_bound
