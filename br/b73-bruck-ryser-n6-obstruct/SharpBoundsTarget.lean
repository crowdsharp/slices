import Mathlib.Data.Real.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum

namespace SharpBounds

/-- Bruck–Ryser obstruction at `n = 6`: no `a, b : ℕ` satisfy `a^2 + b^2 = 6` (`C = 0`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ a b : ℕ, (if a ^ 2 + b ^ 2 = 6 then (1 : ℝ) else 0) ≤ C

end SharpBounds

namespace SharpBounds
private theorem noSix : ∀ a b : ℕ, a^2+b^2≠6 := by
  intro a b h
  have ha : a≤2 := by
    by_contra! ha
    have h9 : 9≤a^2 := Nat.pow_le_pow_left (by omega : 3≤a) 2
    omega
  have hb : b≤2 := by
    by_contra! hb
    have h9 : 9≤b^2 := Nat.pow_le_pow_left (by omega : 3≤b) 2
    omega
  interval_cases a <;> interval_cases b <;> norm_num at h

theorem target_bound : target_pred (0 : ℝ) := by
  intro a b
  simp [noSix a b]

end SharpBounds

#print axioms SharpBounds.target_bound
