import Mathlib.Basic.Real.Basic
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.NormNum

namespace SharpBounds

/-- Legendre 13-adic Valuation v_13(169!) -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ (((padicValNat 13 (Nat.factorial 169)) : ℝ))

end SharpBounds

namespace SharpBounds
theorem target_bound : target_pred (14) := by
  letI : Fact (Nat.Prime 13) := ⟨by norm_num⟩
  have hval : padicValNat 13 (Nat.factorial 169) = 14 := by
    rw [Nat.padicValNat_def,multiplicity_factorial (b:=3) (by decide : Nat.log 13 169 < 3)]
    have hi : Finset.Ico 1 (3:ℕ) = {1,2} := by decide
    rw [hi]
    norm_num
  norm_num [target_pred,hval]
end SharpBounds

#print axioms SharpBounds.target_bound
