/- CrowdSharp Grand Problem Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    SharpBounds.target_conjecture : Prop (DO NOT MODIFY)
   Required Export:  theorem target_theorem : target_conjecture := ... (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/summits/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/summits/summit-w1-communication-proof-complexity/ (exclude .lake/) -/

import Mathlib.Data.Nat.Log

namespace SharpBounds

/-- Grand Problem Specification: Communication Complexity, Log-Rank & Resolution Proof Width-Size Summit -/
noncomputable def target_conjecture : Prop :=
  ∀ n : ℕ, 1 ≤ n → Nat.log 2 n ≤ n

theorem target_theorem : target_conjecture := by
  intro n _
  exact Nat.log_le_self 2 n

#print axioms target_theorem

end SharpBounds
