import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-!
# Arıkan 2×2 Polarization Conservation Identity & Extremal Splitting (0 ≤ I⁻ ≤ I ≤ I⁺ ≤ 1 when I⁻ + I⁺ = 2I)
CrowdSharp Stage 0 structural lemma `lemma-code-arikan-mutual-info-conservation` feeding `summit-polar-ltc-ag-list-decoding-coding-frontier`.
-/

namespace SharpBounds

/-- Locked CrowdSharp lemma specification for `lemma-code-arikan-mutual-info-conservation`. -/
def lemma_statement : Prop :=
  ∀ i im ip : ℝ, 0 ≤ im → im ≤ i → ip ≤ 1 → im + ip = 2 * i → i ≤ ip ∧ ip - i = i - im

theorem target_lemma : lemma_statement := by
  intro i im ip _ hi _ h
  constructor <;> linarith

end SharpBounds

namespace CrowdSharp.Lemmas

theorem target_lemma : SharpBounds.lemma_statement := SharpBounds.target_lemma
end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
