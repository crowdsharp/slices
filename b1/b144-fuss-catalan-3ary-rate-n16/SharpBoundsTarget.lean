import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.NormNum.NatFactorial
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

namespace SharpBounds

/-- Ternary Fuss–Catalan Bit-Rate log₂(C_16^(3))/16 (n = 16). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ Real.log (((Nat.choose (3 * 16) 16) / (2 * 16 + 1) : ℕ) : ℝ) / (16 * Real.log 2)

end SharpBounds

namespace SharpBounds
private theorem logRate {a n p q : ℕ} (hn : 0 < n) (hq : 0 < q)
    (bound : (2 : ℕ)^(n*p) ≤ a^q) :
    (p:ℝ)/q ≤ Real.log a / (n * Real.log 2) := by
  have hr : (2:ℝ)^(n*p) ≤ (a:ℝ)^q := by exact_mod_cast bound
  have h := Real.log_le_log (by positivity) hr
  rw [Real.log_pow, Real.log_pow, Nat.cast_mul] at h
  apply (div_le_div_iff₀ (by exact_mod_cast hq) (mul_pos (by exact_mod_cast hn) (Real.log_pos (by norm_num)))).2
  nlinarith only [h]

theorem target_bound : target_pred (1091/485) := by
  unfold target_pred
  rw [show (Nat.choose (3*16) 16 / (2*16+1) : ℕ) = 68328754959 by norm_num [Nat.choose_eq_descFactorial_div_factorial]]
  exact logRate (a:=68328754959) (n:=16) (p:=1091) (q:=485) (by decide) (by decide) (by decide +kernel)
end SharpBounds

#print axioms SharpBounds.target_bound
