import Mathlib.Basic.Real.Basic
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.NormNum

namespace SharpBounds

/-- Legendre 17-adic Valuation v_17(306!) -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ (((padicValNat 17 (Nat.factorial 306)) : ℝ))

end SharpBounds

namespace SharpBounds
theorem target_bound : target_pred (19) := by
  letI : Fact (Nat.Prime 17) := ⟨by norm_num⟩
  have hval : padicValNat 17 (Nat.factorial 306) = 19 := by
    rw [Nat.padicValNat_def,multiplicity_factorial (b:=3) (by decide : Nat.log 17 306 < 3)]
    have hi : Finset.Ico 1 (3:ℕ) = {1,2} := by decide
    rw [hi]
    norm_num
  norm_num [target_pred,hval]
end SharpBounds

#print axioms SharpBounds.target_bound
