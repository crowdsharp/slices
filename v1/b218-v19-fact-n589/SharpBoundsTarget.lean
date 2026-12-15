import Mathlib.Basic.Real.Basic
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.NormNum

namespace SharpBounds

/-- Legendre 19-adic Valuation v_19(589!) -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ (((padicValNat 19 (Nat.factorial 589)) : ℝ))

end SharpBounds

namespace SharpBounds
theorem exact_factorial_valuation : padicValNat 19 (Nat.factorial 589) = 32 := by
  letI : Fact (Nat.Prime 19) := ⟨by norm_num⟩
  have hlog : Nat.log 19 589 < 3 :=
    (Nat.log_lt_iff_lt_pow (by norm_num : 1 < 19) (by norm_num : 589 ≠ 0)).2 (by norm_num)
  rw [Nat.padicValNat_def, multiplicity_factorial hlog]
  have hi : Finset.Ico 1 (3 : ℕ) = {1, 2} := by decide
  rw [hi]
  norm_num

theorem target_bound : target_pred (32 : ℝ) := by
  norm_num [target_pred, exact_factorial_valuation]

theorem upper_bound_for_any_valid_constant (C : ℝ) (h : target_pred C) : C ≤ (32 : ℝ) := by
  simpa [target_pred, exact_factorial_valuation] using h

end SharpBounds

#print axioms SharpBounds.target_bound
#print axioms SharpBounds.upper_bound_for_any_valid_constant
