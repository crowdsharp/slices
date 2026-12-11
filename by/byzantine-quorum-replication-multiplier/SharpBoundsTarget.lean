import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.ByzantineQuorumReplicationMultiplier (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : ByzantineQuorumReplicationMultiplier (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/by/byzantine-quorum-replication-multiplier/ (exclude .lake/) -/


open scoped Classical

namespace SharpBounds

/-- Modular Non-Mathlib Component Constant — Byzantine Fault-Tolerant Replication Slope ((n − 1) / f ≥ C for Liveness + Honest Quorum Intersection) (`byzantine-quorum-replication-multiplier`):
    Largest universal constant C ≤ 3 such that Q ≤ n − f and n + f + 1 ≤ 2Q (with f ≥ 1) forces C · f + 1 ≤ n. -/
def ByzantineQuorumReplicationMultiplier (C : ℝ) : Prop :=
  0 < C ∧
  ∀ (n f Q : ℕ), 1 ≤ f →
    Q ≤ n - f → n + f + 1 ≤ 2 * Q →
    C * (f : ℝ) + 1 ≤ (n : ℝ)

theorem target_bound : ByzantineQuorumReplicationMultiplier (3) := by
  refine ⟨by norm_num, ?_⟩
  intro n f Q hf hQ h
  have hn : 3 * f + 1 ≤ n := by omega
  exact_mod_cast hn

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
