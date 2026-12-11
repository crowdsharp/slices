/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.lemma_sophie_germain_quartic_ring_identity_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : lemma_sophie_germain_quartic_ring_identity_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-sophie-germain-quartic-ring-identity`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-sophie-germain-quartic-ring-identity/ (exclude .lake/) -/

import Mathlib.Tactic.Ring

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Sophie Germain Polynomial Factorization (a⁴ + 4 b⁴ = ((a − b)² + b²)((a + b)² + b²)) (`lemma-sophie-germain-quartic-ring-identity`): Proves Sophie Germain's non-trivial factorization of a⁴ + 4 b⁴ over every commutative ring. -/
def lemma_sophie_germain_quartic_ring_identity_spec : Prop :=
  ∀ {R : Type} [CommRing R] (a b : R),
    a ^ 4 + 4 * b ^ 4 = ((a - b) ^ 2 + b ^ 2) * ((a + b) ^ 2 + b ^ 2)

private theorem quartic_factorization {R : Type} [CommRing R] (a b : R) :
    a^4+4*b^4 = ((a-b)^2+b^2)*((a+b)^2+b^2) := by ring

theorem target_lemma : lemma_sophie_germain_quartic_ring_identity_spec := by
  exact @quartic_factorization

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
