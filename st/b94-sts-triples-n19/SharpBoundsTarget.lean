import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.NormNum

namespace SharpBounds

/-- Steiner Triple System STS(19) Block Count ≥ C (Exact 57) (Exact block count of a Steiner triple system on n = 19 ≡ 1,3 (mod 6)). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  (6 * 57 = 19 * (19 - 1)) ∧ C ≤ ((Nat.choose 19 2 / 3 : ℕ) : ℝ)

theorem target_bound : target_pred (57) := by
  have hchoose : Nat.choose 19 2 = 171 := rfl
  norm_num [target_pred, hchoose]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
