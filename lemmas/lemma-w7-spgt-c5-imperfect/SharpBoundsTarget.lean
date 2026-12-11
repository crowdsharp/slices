import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Pi

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Non-Mathlib Landmark Lemma — 5-Cycle C₅ Is Imperfect (ω(C₅) = 2 < 3 = χ(C₅)) (`lemma-w7-spgt-c5-imperfect`):
    Certifies that the smallest odd hole C₅ fails χ = ω, establishing necessity of the Berge condition. -/
def lemma_w7_spgt_c5_imperfect_spec : Prop :=
  ∀ (c : Fin 5 → Fin 2), ∃ i : Fin 5, c i = c (i + 1)

theorem target_lemma : lemma_w7_spgt_c5_imperfect_spec := by
  unfold lemma_w7_spgt_c5_imperfect_spec
  decide +kernel

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
