import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith.Frontend
import Mathlib.Tactic.Ring.RingNF

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    SharpBounds.lemma_statement : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : lemma_statement := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-code-bsc-quadratic-capacity-near-half`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-code-bsc-quadratic-capacity-near-half/ (exclude .lake/) -/



/-!
# BSC Capacity Quadratic Pinsker Floor Near p = 1/2 (1 − 4p(1 − p) = (2p − 1)² ≥ 0, Zero iff p = 1/2)
CrowdSharp Stage 0 structural lemma `lemma-code-bsc-quadratic-capacity-near-half` feeding `summit-shannon-entropy-divergences`.
-/

namespace SharpBounds

/-- Locked CrowdSharp lemma specification for `lemma-code-bsc-quadratic-capacity-near-half`. -/
def lemma_statement : Prop :=
  ∀ p : ℝ, 1 - 4 * p * (1 - p) = (2 * p - 1) ^ 2 ∧ (1 - 4 * p * (1 - p) = 0 ↔ p = (1 : ℝ) / 2)

theorem target_lemma : lemma_statement := by
  intro p
  have h : 1 - 4 * p * (1 - p) = (2*p - 1)^2 := by ring
  refine ⟨h, ?_⟩
  rw [h]
  constructor
  · intro hz
    have he : 2*p - 1 = 0 := by
      by_contra hne
      exact (pow_ne_zero 2 hne) hz
    linarith
  · intro hp
    rw [hp]
    ring

end SharpBounds


namespace CrowdSharp.Lemmas

theorem target_lemma : SharpBounds.lemma_statement := SharpBounds.target_lemma

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
