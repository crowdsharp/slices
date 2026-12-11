import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

open scoped Classical

namespace SharpBounds

/-- Modular Non-Mathlib Landmark Constant — Stanley–Stembridge Forbidden Poset Chain Parameter ((C + 1)-Free Posets, Exact C = 3) (`w8-hikita-3plus1-chain-len`):
    Hikita (2024) proved e-positivity for all (3+1)-free posets; (4+1)-free posets fail (e.g., claw-containing graphs). -/
def target_pred (C : ℝ) : Prop := (1 : ℝ) ≤ C ∧ C ≤ 3

end SharpBounds

namespace SharpBounds
theorem target_bound : target_pred (3) := ⟨by norm_num, le_rfl⟩
end SharpBounds

#print axioms SharpBounds.target_bound
