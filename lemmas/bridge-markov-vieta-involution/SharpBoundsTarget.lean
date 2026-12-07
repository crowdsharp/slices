/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit OR PR to https://github.com/crowdsharp/slices under slices/lemmas/bridge-markov-vieta-involution/ -/

import Mathlib.Tactic.Linarith

namespace CrowdSharp.Lemmas



/-- Exact Vieta-jumping involution preserving the Markov Diophantine equation x² + y² + z² = 3xyz. -/
def bridge_markov_vieta_spec : Prop :=
  ∀ (x y z : ℤ), x ^ 2 + y ^ 2 + z ^ 2 = 3 * x * y * z →
    x ^ 2 + y ^ 2 + (3 * x * y - z) ^ 2 = 3 * x * y * (3 * x * y - z)

theorem target_lemma : bridge_markov_vieta_spec := by
  intro x y z h
  nlinarith only [h]

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
