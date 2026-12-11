import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Marchenko–Pastur Spectral Support Identity ([λ_−, λ_+] = [(1−√γ)², (1+√γ)²] Has Mean 1 + γ and Width 4√γ; At γ = 1 Gives [0, 4])
CrowdSharp Stage 0 structural lemma `lemma-opt-marchenko-pastur-edges-aspect-ratio-algebra` feeding `summit-convex-optimization-random-matrices-highdim-stats-frontier`.
-/

namespace SharpBounds

/-- Locked CrowdSharp lemma specification for `lemma-opt-marchenko-pastur-edges-aspect-ratio-algebra`. -/
def lemma_statement : Prop :=
  ∀ sg : ℝ, (((1 + sg) ^ 2 + (1 - sg) ^ 2) / 2 = 1 + sg ^ 2) ∧ ((1 + sg) ^ 2 - (1 - sg) ^ 2 = 4 * sg) ∧ ((1 + (1 : ℝ)) ^ 2 = 4)

theorem target_lemma : lemma_statement := by
  intro sg
  refine ⟨by ring, by ring, by norm_num⟩

end SharpBounds

namespace CrowdSharp.Lemmas

theorem target_lemma : SharpBounds.lemma_statement := SharpBounds.target_lemma

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
