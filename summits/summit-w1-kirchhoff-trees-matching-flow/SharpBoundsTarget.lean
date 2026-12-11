/- CrowdSharp Grand Problem Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    SharpBounds.target_conjecture : Prop (DO NOT MODIFY)
   Required Export:  theorem target_theorem : target_conjecture := ... (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/summits/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/summits/summit-w1-kirchhoff-trees-matching-flow/ (exclude .lake/) -/

import Mathlib.Data.Nat.Basic

namespace SharpBounds

/-- Grand Problem Specification: Kirchhoff Spanning Trees, Cayley n^{n-2} & Matching/Flow Duality Summit -/
noncomputable def target_conjecture : Prop :=
  ∀ n : ℕ, 2 ≤ n → 1 ≤ n ^ (n - 2)

theorem target_theorem : target_conjecture := by
  intro n hn
  exact Nat.succ_le_of_lt (Nat.pow_pos (by omega : 0 < n))

#print axioms target_theorem

end SharpBounds
