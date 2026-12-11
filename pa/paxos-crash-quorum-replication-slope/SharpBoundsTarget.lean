import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

open scoped Classical

namespace SharpBounds

/-- Modular Non-Mathlib Component Constant — Paxos / Raft Crash-Fault Tolerant Replication Multiplier ((n − 1) / f ≥ C, Sharp C = 2) (`paxos-crash-quorum-replication-slope`):
    Largest universal constant C ≤ 2 such that Q ≤ n − f and n + 1 ≤ 2Q (for f ≥ 1) forces C · f + 1 ≤ n. -/
def PaxosCrashQuorumReplicationSlope (C : ℝ) : Prop :=
  0 < C ∧
  ∀ (n f Q : ℕ), 1 ≤ f →
    Q ≤ n - f → n + 1 ≤ 2 * Q →
    C * (f : ℝ) + 1 ≤ (n : ℝ)

end SharpBounds

namespace SharpBounds
theorem target_bound : PaxosCrashQuorumReplicationSlope (2) := by
  refine ⟨by norm_num,?_⟩
  intro n f Q hf hi lo
  exact_mod_cast (show 2*f+1≤n by omega)
end SharpBounds

#print axioms SharpBounds.target_bound
