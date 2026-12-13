import Mathlib.Data.Nat.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum

namespace CrowdSharp.Lemmas

/-- Bruck–Ryser Sum-of-Two-Squares Obstruction at n = 6 -/
noncomputable def lem_b73_bruck_ryser_6_spec : Prop :=
  ∀ a b : ℕ, a ^ 2 + b ^ 2 ≠ 6

theorem target_lemma : lem_b73_bruck_ryser_6_spec := by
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

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
