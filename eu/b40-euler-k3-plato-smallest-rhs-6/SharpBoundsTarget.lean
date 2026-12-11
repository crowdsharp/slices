/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under eu/b40-euler-k3-plato-smallest-rhs-6/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases

namespace SharpBounds

/-- Smallest Positive Base d ≥ 2 Solving a³ + b³ + c³ = d³ with 1 ≤ a < b < c ≤ C (`min{d >= 2 : exists 1 <= a < b < c, a^3 + b^3 + c^3 = d^3} <= C  (12 -> sharp 6 via 3^3 + 4^3 + 5^3 = 6^3)`). -/
def target_pred (C : ℝ) : Prop :=
  ∃ a b c d : ℕ, 1 ≤ a ∧ a < b ∧ b < c ∧ 2 ≤ d ∧ a ^ 3 + b ^ 3 + c ^ 3 = d ^ 3 ∧ (d : ℝ) ≤ C

theorem target_bound : target_pred (6) := by
  exact ⟨3, 4, 5, 6, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
