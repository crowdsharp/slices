import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Tactic.LinearCombination

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.lemma_markov_triple_identity_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : lemma_markov_triple_identity_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-markov-triple-identity`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-markov-triple-identity/ (exclude .lake/) -/



namespace CrowdSharp.Lemmas

/-- Markov Equation Vieta Jumping: x² + y² + z² = 3xyz ⇒ (x, y, 3xy - z) Is Also a Solution -/
noncomputable def lemma_markov_triple_identity_spec : Prop :=
  ∀ x y z : ℤ,
    x ^ 2 + y ^ 2 + z ^ 2 = 3 * x * y * z →
    x ^ 2 + y ^ 2 + (3 * x * y - z) ^ 2 = 3 * x * y * (3 * x * y - z)

theorem target_lemma : lemma_markov_triple_identity_spec := by
  intro x y z h
  linear_combination h

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
