import Mathlib.Data.Nat.Basic

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lemmas/spec_lemma_bft_quorum_honest_intersection_3f1/ -/



open scoped Classical

namespace CrowdSharp.Lemmas

/-- Byzantine Quorum Liveness-Safety Duality (Q ≤ n − f & 2Q − n ≥ f + 1 ⟺ n ≥ 3f + 1) (`lemma-bft-quorum-honest-intersection-3f1`): Proves that a Byzantine quorum system simultaneously guarantees Liveness (at least one quorum of size Q ≤ n − f survives f crashed/silent traitors) and Safety (any two quorums overlap in 2Q − n ≥ f + 1 ≥ 1 honest node beyond f equivocating traitors) if and only if n ≥ 3f + 1. -/
def lemma_bft_quorum_honest_intersection_3f1_spec : Prop :=
  ∀ (n f : ℕ),
    (∃ Q : ℕ, Q ≤ n - f ∧ n + f + 1 ≤ 2 * Q) ↔ 3 * f + 1 ≤ n

theorem target_lemma : lemma_bft_quorum_honest_intersection_3f1_spec := by
  intro n f
  constructor
  · rintro ⟨Q, hQ, h⟩
    omega
  · intro h
    exact ⟨n - f, le_rfl, by omega⟩

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
