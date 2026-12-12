import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Tactic.LinearCombination

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.dioph_markov_vieta_involution_preserves_eq : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : dioph_markov_vieta_involution_preserves_eq := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-dioph-markov-vieta-involution-preserves-eq`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-dioph-markov-vieta-involution-preserves-eq/ (exclude .lake/) -/



/-!
# Markov Vieta Jumping Identity: x² + y² + z² = 3xyz ⟹ x² + y² + (3xy − z)² = 3xy(3xy − z)
CrowdSharp Structural Lemma `lemma-dioph-markov-vieta-involution-preserves-eq` (Diophantine & Transcendence — `summit-hurwitz-markov-spectrum`).
-/

namespace CrowdSharp.Lemmas

/-- Locked CrowdSharp lemma specification for `lemma-dioph-markov-vieta-involution-preserves-eq`. -/
def dioph_markov_vieta_involution_preserves_eq : Prop :=
  ∀ x y z : ℤ, x ^ 2 + y ^ 2 + z ^ 2 = 3 * x * y * z →
    x ^ 2 + y ^ 2 + (3 * x * y - z) ^ 2 = 3 * x * y * (3 * x * y - z)

theorem target_lemma : dioph_markov_vieta_involution_preserves_eq := by
  intro x y z h
  linear_combination h

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
