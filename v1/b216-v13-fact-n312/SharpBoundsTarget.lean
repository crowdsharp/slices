import Mathlib.Basic.Real.Basic
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.NormNum

namespace SharpBounds

/-- Legendre 13-adic Valuation v_13(312!) -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ (((padicValNat 13 (Nat.factorial 312)) : ℝ))

end SharpBounds

namespace SharpBounds
theorem exact_factorial_valuation : padicValNat 13 (Nat.factorial 312) = 25 := by
  letI : Fact (Nat.Prime 13) := ⟨by norm_num⟩
  have hlog : Nat.log 13 312 < 3 :=
    (Nat.log_lt_iff_lt_pow (by norm_num : 1 < 13) (by norm_num : 312 ≠ 0)).2 (by norm_num)
  rw [Nat.padicValNat_def, multiplicity_factorial hlog]
  have hi : Finset.Ico 1 (3 : ℕ) = {1, 2} := by decide
  rw [hi]
  norm_num

theorem target_bound : target_pred (25 : ℝ) := by
  norm_num [target_pred, exact_factorial_valuation]

theorem upper_bound_for_any_valid_constant (C : ℝ) (h : target_pred C) : C ≤ (25 : ℝ) := by
  simpa [target_pred, exact_factorial_valuation] using h

end SharpBounds

#print axioms SharpBounds.target_bound
#print axioms SharpBounds.upper_bound_for_any_valid_constant
