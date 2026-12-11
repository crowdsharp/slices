import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# First Law of Black Hole Mechanics & Hawking Temperature Cancel Surface Gravity κ to Yield 1/4 ((κ / (8π)) / (κ / (2π)) = 1/4 Identically for All κ > 0!)
CrowdSharp Stage 0 structural lemma `lemma-mphys-hawking-first-law-surface-gravity-quarter` feeding `summit-quantum-many-body-stability-black-hole-relativity-frontier`.
-/

namespace SharpBounds

/-- Locked CrowdSharp lemma specification for `lemma-mphys-hawking-first-law-surface-gravity-quarter`. -/
def lemma_statement : Prop :=
  ∀ kap pi_val : ℝ, 0 < kap → 0 < pi_val → (kap / (8 * pi_val)) / (kap / (2 * pi_val)) = (1 : ℝ) / 4

theorem target_lemma : lemma_statement := by
  intro k p hk hp
  field_simp
  <;> ring

end SharpBounds

namespace CrowdSharp.Lemmas

theorem target_lemma : SharpBounds.lemma_statement := SharpBounds.target_lemma

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
