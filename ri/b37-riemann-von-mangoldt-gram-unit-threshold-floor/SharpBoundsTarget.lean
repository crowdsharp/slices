import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace SharpBounds

/-- Riemann–von Mangoldt Smooth Unit-Zero Height T ≥ C Solving (T/(2π)) log(T/(2πe)) + 7/8 = 1 (`forall T > 0, (T / (2*pi)) * log(T / (2*pi*e)) + 7/8 = 1 -> T >= C  (17.8478365...)`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ T : ℝ, 0 < T ∧ (T / (2 * Real.pi)) * Real.log (T / (2 * Real.pi * Real.exp 1)) + 7 / 8 = 1 → C ≤ T

end SharpBounds

namespace SharpBounds
theorem target_bound : target_pred (1784783651/100000000) := by
  intro T ⟨hT,he⟩
  by_contra! hsmall
  let v := T/(2*Real.pi)
  have hv : 0<v := div_pos hT (by positivity)
  have hupper : v < 14202857020313/5000000000000 := by
    apply (div_lt_iff₀ (by positivity : 0<2*Real.pi)).2
    linarith only [hsmall, Real.pi_gt_d20]
  rw [show T/(2*Real.pi*Real.exp 1)=v/Real.exp 1 by dsimp [v]; ring,
      Real.log_div hv.ne' (Real.exp_pos 1).ne', Real.log_exp] at he
  change v * (Real.log v - 1) + 7/8 = 1 at he
  have hlog : (2610013076789/2500000000000:ℝ) ≤ Real.log v := by
    apply (mul_le_mul_iff_right₀ hv).mp
    nlinarith only [hupper,he]
  have hx := Real.exp_le_exp.mpr hlog
  rw [Real.exp_log hv] at hx
  have ht := Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ)≤2610013076789/2500000000000) 16
  norm_num [Finset.sum_range_succ,Nat.factorial] at ht
  linarith only [hupper,hx,ht]
end SharpBounds

#print axioms SharpBounds.target_bound
