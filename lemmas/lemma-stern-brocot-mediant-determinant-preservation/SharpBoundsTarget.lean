import Mathlib.Data.Int.Basic
import Mathlib.Tactic.Ring

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stern–Brocot Mediant Unimodular Determinant Preservation (bc − ad = 1 ⟹ b(a+c) − a(b+d) = 1 ∧ (b+d)c − (a+c)d = 1) (`lemma-stern-brocot-mediant-determinant-preservation`): Proves that taking the mediant (a + c)/(b + d) splits a unimodular SL₂(ℤ) cone [[a, c], [b, d]] into two unimodular sub-cones of determinant 1. -/
def lemma_stern_brocot_mediant_determinant_preservation_spec : Prop :=
  ∀ a b c d : ℤ,
    b * (a + c) - a * (b + d) = b * c - a * d ∧
    (b + d) * c - (a + c) * d = b * c - a * d


theorem target_lemma : lemma_stern_brocot_mediant_determinant_preservation_spec := by
  intro a b c d
  constructor <;> ring

#print axioms target_lemma

end CrowdSharp.Lemmas
