import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/ta/b30-taxicab-ta3-witness/ (exclude .lake/) -/


namespace SharpBounds

/-- Smallest positive integer `n ≤ C` expressible as a sum of two positive cubes in two distinct ways (`C = 1729` exact). -/
def target_pred (C : ℝ) : Prop :=
  ∃ a b c d : ℕ, 0 < a ∧ a < c ∧ c < d ∧ d < b ∧
    a ^ 3 + b ^ 3 = c ^ 3 + d ^ 3 ∧ ((a ^ 3 + b ^ 3 : ℕ) : ℝ) ≤ C

theorem target_bound : target_pred (1729) := by
  exact ⟨1,12,9,10,by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,by norm_num⟩

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
