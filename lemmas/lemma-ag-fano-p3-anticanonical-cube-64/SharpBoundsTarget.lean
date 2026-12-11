import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-!
# Projective 3-Space Anticanonical Degree Identity (−K_{ℙⁿ} = 𝒪(n + 1) ⇒ (3 + 1)³ = 64 on ℙ³)
CrowdSharp Stage 0 structural lemma `lemma-ag-fano-p3-anticanonical-cube-64` feeding `summit-birational-mmp-enumerative-sheaf-ag-frontier`.
-/

namespace SharpBounds

/-- Locked CrowdSharp lemma specification for `lemma-ag-fano-p3-anticanonical-cube-64`. -/
def lemma_statement : Prop :=
  (((3 : ℝ) + 1) ^ 3 = 64) ∧ (∀ d : ℝ, 1 ≤ d → d ≤ 4 → d ^ 3 ≤ 64)

theorem target_lemma : lemma_statement := by
  refine ⟨by norm_num, ?_⟩
  intro d hlo hhi
  calc
    d^3 ≤ (4:ℝ)^3 := pow_le_pow_left₀ (by linarith) hhi _
    _ = 64 := by norm_num

end SharpBounds

namespace CrowdSharp.Lemmas

theorem target_lemma : SharpBounds.lemma_statement := SharpBounds.target_lemma

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
