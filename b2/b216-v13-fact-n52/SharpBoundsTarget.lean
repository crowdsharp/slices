import Mathlib.Basic.Real.Basic
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.NormNum

namespace SharpBounds

/-- Legendre 13-adic Valuation v_13(52!) -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ (((padicValNat 13 (Nat.factorial 52)) : ℝ))

end SharpBounds

namespace SharpBounds
theorem target_bound : target_pred (4) := by
  letI : Fact (Nat.Prime 13) := ⟨by norm_num⟩
  have hval : padicValNat 13 (Nat.factorial 52) = 4 := by
    rw [Nat.padicValNat_def,multiplicity_factorial (b:=2) (by decide : Nat.log 13 52 < 2)]
    have hi : Finset.Ico 1 (2:ℕ) = {1} := by decide
    rw [hi]
    norm_num
  norm_num [target_pred,hval]
end SharpBounds

#print axioms SharpBounds.target_bound
