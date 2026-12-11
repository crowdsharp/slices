import Mathlib.Data.Nat.Basic

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Open Frontier Foundation Lemma — Akbulut–Kirby Presentation AK(n) Has Total Relator Length 2n + 7 (`lemma-w7-ac-ak2-relator-lengths`):
    Certifies the exact word length 2n + 7 of the benchmark Akbulut–Kirby candidate counterexamples (13 for AK(3)). -/
def lemma_w7_ac_ak2_relator_lengths_spec : Prop :=
  ∀ (n : ℕ), 6 + (n + (n + 1)) = 2 * n + 7

theorem target_lemma : lemma_w7_ac_ak2_relator_lengths_spec := by
  intro n
  omega

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
