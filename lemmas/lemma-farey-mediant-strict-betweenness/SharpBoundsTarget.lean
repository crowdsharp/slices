import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Farey Mediant Strict Ordering (b, d > 0 ∧ a/b < c/d ⟹ a/b < (a + c)/(b + d) < c/d) (`lemma-farey-mediant-strict-betweenness`): Proves that the mediant of two strictly ordered fractions with positive denominators always lies strictly between them. -/
def lemma_farey_mediant_strict_betweenness_spec : Prop :=
  ∀ a b c d : ℝ, 0 < b → 0 < d → a / b < c / d →
    a / b < (a + c) / (b + d) ∧ (a + c) / (b + d) < c / d


theorem target_lemma : lemma_farey_mediant_strict_betweenness_spec := by
  intro a b c d hb hd h
  have hs := add_pos hb hd
  have hc := (div_lt_div_iff₀ hb hd).mp h
  constructor
  · apply (div_lt_div_iff₀ hb hs).mpr
    nlinarith only [hc]
  · apply (div_lt_div_iff₀ hs hd).mpr
    nlinarith only [hc]

#print axioms target_lemma

end CrowdSharp.Lemmas
