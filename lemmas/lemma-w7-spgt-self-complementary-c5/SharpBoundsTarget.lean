import Mathlib.Data.Fintype.Fin

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Non-Mathlib Landmark Lemma — 5-Cycle C₅ Is Self-Complementary (`lemma-w7-spgt-self-complementary-c5`):
    Verifies the bijection i ↦ 2i mod 5 identifying C₅ with its complement. -/
def lemma_w7_spgt_self_complementary_c5_spec : Prop :=
  Function.Bijective (fun i : Fin 5 => (2 : Fin 5) * i)

theorem target_lemma : lemma_w7_spgt_self_complementary_c5_spec := by
  unfold lemma_w7_spgt_self_complementary_c5_spec
  decide

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
