/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under ha/b43-hardy-ramanujan-taxicab-1729-upper/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases

namespace SharpBounds

/-- Hardy–Ramanujan Taxicab Number Ta(2) = min{n : 2 Distinct Positive Cube Pairs Sum to n} ≤ C (`min{n : exists 1<=a<b, 1<=c<d, a<c, a^3+b^3 = n and c^3+d^3 = n} <= C  (4104 -> sharp 1729)`). -/
def target_pred (C : ℝ) : Prop :=
  ∃ a b c d n : ℕ, 1 ≤ a ∧ a < b ∧ 1 ≤ c ∧ c < d ∧ a < c ∧ a ^ 3 + b ^ 3 = n ∧ c ^ 3 + d ^ 3 = n ∧ (n : ℝ) ≤ C

theorem target_bound : target_pred (1729) := by
  exact ⟨1, 12, 9, 10, 1729, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
