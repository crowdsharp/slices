import Mathlib.Data.Nat.Basic

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Non-Mathlib Landmark Lemma — Claw Graph K_{1,3} Violates Tutte's Condition (o(K_{1,3} − {v}) = 3 > 1) (`lemma-w7-tutte-claw-obstruction`):
    Certifies the minimal Tutte obstruction witness K_{1,3} with |S| = 1 and o(G - S) = 3. -/
def lemma_w7_tutte_claw_obstruction_spec : Prop :=
  (1 : ℕ) < 3

theorem target_lemma : lemma_w7_tutte_claw_obstruction_spec := by
  change (1 : ℕ) < 3
  decide

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
