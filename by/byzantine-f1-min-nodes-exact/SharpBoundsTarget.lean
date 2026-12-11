import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.ByzantineF1MinNodesExactBound (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : ByzantineF1MinNodesExactBound (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/by/byzantine-f1-min-nodes-exact/ (exclude .lake/) -/


open scoped Classical

namespace SharpBounds

/-- Modular Non-Mathlib Component Constant — Minimum Cluster Size for Single-Traitor Byzantine Consensus (f = 1 ⟹ n ≥ 4) (`byzantine-f1-min-nodes-exact`):
    Exact minimum replica count C = 4 required for f = 1 non-blocking Byzantine quorum intersection. -/
def ByzantineF1MinNodesExactBound (C : ℝ) : Prop :=
  0 < C ∧
  ∀ (n Q : ℕ), Q ≤ n - 1 → n + 2 ≤ 2 * Q →
    C ≤ (n : ℝ)

theorem target_bound : ByzantineF1MinNodesExactBound (4) := by
  refine ⟨by norm_num, ?_⟩
  intro n Q hQ h
  have hn : 4 ≤ n := by omega
  exact_mod_cast hn

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
