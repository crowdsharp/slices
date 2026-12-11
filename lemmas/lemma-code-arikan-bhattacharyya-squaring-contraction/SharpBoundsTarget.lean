import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-!
# Polarization Bhattacharyya Good-Channel Quadratic Drop (Z(W⁺) = Z² ≤ Z & Bad-Channel Ceiling 2Z − Z² ≤ 1)
CrowdSharp Stage 0 structural lemma `lemma-code-arikan-bhattacharyya-squaring-contraction` feeding `summit-polar-ltc-ag-list-decoding-coding-frontier`.
-/

namespace SharpBounds

/-- Locked CrowdSharp lemma specification for `lemma-code-arikan-bhattacharyya-squaring-contraction`. -/
def lemma_statement : Prop :=
  ∀ z : ℝ, 0 ≤ z → z ≤ 1 → z ^ 2 ≤ z ∧ 2 * z - z ^ 2 ≤ 1 ∧ 0 ≤ 2 * z - z ^ 2

theorem target_lemma : lemma_statement := by
  intro z h₀ h₁
  have h := mul_nonneg h₀ (sub_nonneg.mpr h₁)
  have ht := sq_nonneg (1-z)
  constructor
  · nlinarith only [h]
  · constructor
    · nlinarith only [ht]
    · nlinarith only [h,h₀]

end SharpBounds

namespace CrowdSharp.Lemmas

theorem target_lemma : SharpBounds.lemma_statement := SharpBounds.target_lemma
end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
