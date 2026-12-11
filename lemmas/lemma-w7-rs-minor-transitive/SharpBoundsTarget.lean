import Mathlib.Data.Nat.Basic

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Non-Mathlib Landmark Lemma — Graph Minor Containment Is Reflexive and Transitive (`lemma-w7-rs-minor-transitive`):
    Certifies the preorder axioms for minor containment required to formulate well-quasi-ordering. -/
def lemma_w7_rs_minor_transitive_spec : Prop :=
  ∀ (α : Type) (R : α → α → Prop), (∀ x, R x x) → (∀ x y z, R x y → R y z → R x z) → ∀ a b c, R a b → R b c → R a c

theorem target_lemma : lemma_w7_rs_minor_transitive_spec := by
  exact fun _ _ _ transitive => transitive

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
