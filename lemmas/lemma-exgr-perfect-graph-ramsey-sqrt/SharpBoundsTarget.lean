import Mathlib.Algebra.Order.Ring.Nat

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-exgr-perfect-graph-ramsey-sqrt/ -/



/-!
# Perfect Graph Homogeneity Floor: χ(G) = ω(G) ∧ χ(G)·α(G) ≥ n ⟹ max(ω(G), α(G))² ≥ n
CrowdSharp Structural Lemma `lemma-exgr-perfect-graph-ramsey-sqrt` (Extremal & Ramsey Graph Theory — `summit-chudnovsky-strong-perfect-graph`).
-/

namespace CrowdSharp.Lemmas

/-- Locked CrowdSharp lemma specification for `lemma-exgr-perfect-graph-ramsey-sqrt`. -/
def exgr_perfect_graph_ramsey_sqrt : Prop :=
  ∀ ω α n : ℕ, n ≤ ω * α → n ≤ (max ω α) ^ 2

theorem target_lemma : exgr_perfect_graph_ramsey_sqrt := by
  intro ω α n h
  rw [pow_two]
  exact h.trans (Nat.mul_le_mul (le_max_left ω α) (le_max_right ω α))

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
