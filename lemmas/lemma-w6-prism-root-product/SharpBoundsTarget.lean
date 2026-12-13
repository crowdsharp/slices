import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace CrowdSharp.Lemmas

/-- Prism Eigenvalue Conjugate Product (2+√3)(2-√3) = 1. -/
noncomputable def lemma_w6_prism_root_product_spec : Prop :=
  (2 + Real.sqrt 3) * (2 - Real.sqrt 3) = 1

theorem target_lemma : lemma_w6_prism_root_product_spec := by
  have h : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  unfold lemma_w6_prism_root_product_spec
  nlinarith only [h]

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
