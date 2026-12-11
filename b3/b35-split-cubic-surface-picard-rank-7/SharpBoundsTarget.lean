import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.NormNum

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/sp/b35-split-cubic-surface-picard-rank-7/ (exclude .lake/) -/


namespace SharpBounds

/-- Geometric Picard Rank ρ(S) = 1 + 6 = C of a Smooth Cubic Surface Blown Up at 6 Points in ℙ² (`Rank of unimodular odd hyperbolic lattice I_{1,6} (diag(1, -1, -1, -1, -1, -1, -1)) = C = 7`). -/
def target_pred (C : ℝ) : Prop :=
  ∃ r : ℕ, (r : ℝ) = C ∧ 1 ≤ r ∧ (r + Nat.choose (r - 1) 2 + (r - 1) = 28)

theorem target_bound : target_pred (7) := by
  exact ⟨7,rfl,by decide,by decide⟩

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
