/- CrowdSharp Grand Problem Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    SharpBounds.target_conjecture : Prop (DO NOT MODIFY)
   Required Export:  theorem target_theorem : target_conjecture := ... (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/summits/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/summits/summit-w1-central-binomial-catalan/ (exclude .lake/) -/

import Mathlib.Data.Nat.Choose.Central

namespace SharpBounds

/-- Grand Problem Specification: Central Binomial C(2n,n), Catalan Numbers & Lattice Path Frontiers Summit -/
noncomputable def target_conjecture : Prop :=
  ∀ n : ℕ, (n + 1) * (Nat.choose (2 * n) n / (n + 1)) = Nat.choose (2 * n) n

theorem target_theorem : target_conjecture := by
  intro n
  exact Nat.mul_div_cancel' (Nat.succ_dvd_centralBinom n)

#print axioms target_theorem

end SharpBounds
