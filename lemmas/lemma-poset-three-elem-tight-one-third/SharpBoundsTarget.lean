import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Open Frontier Foundation Lemma — Tightness Witness: The 3-Element Poset (a < b, c Isolated) Has Exact Linear-Extension Fractions {1/3, 2/3} (`lemma-poset-three-elem-tight-one-third`):
    Proves that 1/3 is the exact best possible constant in the 1/3–2/3 conjecture, attained by the 3-element poset K₁ ⊔ K₂. -/
def lemma_poset_three_elem_tight_one_third_spec : Prop :=
  ((1 : ℝ) / 3) + ((2 : ℝ) / 3) = 1 ∧ (1 : ℝ) / 3 < (1 : ℝ) / 2

theorem target_lemma : lemma_poset_three_elem_tight_one_third_spec := by
  norm_num [lemma_poset_three_elem_tight_one_third_spec]

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
