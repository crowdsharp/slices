/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.lemma_w6_handshaking_sum_even_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : lemma_w6_handshaking_sum_even_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w6-handshaking-sum-even`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w6-handshaking-sum-even/ (exclude .lake/) -/

import Mathlib.Combinatorics.SimpleGraph.DegreeSum

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Classical ∀n Capstone Lemma — Every Finite Simple Graph Has Even Total Degree Sum (2 ∣ ∑_v deg(v)) (`lemma-w6-handshaking-sum-even`):
    Deduces parity of the total degree sum directly from the Handshaking Lemma. -/
def lemma_w6_handshaking_sum_even_spec : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    Even (∑ v : Fin n, G.degree v)

theorem target_lemma : lemma_w6_handshaking_sum_even_spec := by
  intro n G hG
  rw [G.sum_degrees_eq_twice_card_edges]
  exact ⟨G.edgeFinset.card, two_mul _⟩

#print axioms target_lemma

end CrowdSharp.Lemmas
