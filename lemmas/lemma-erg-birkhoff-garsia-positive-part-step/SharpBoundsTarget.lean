import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-!
# Garsia Maximal Ergodic Telescoping Step (f + M_n⁺ ≥ M_{n+1} on {M_{n+1} > 0})
CrowdSharp Stage 0 structural lemma `lemma-erg-birkhoff-garsia-positive-part-step` feeding `summit-ergodic-rigidity-kam-chaos-arithmetic-dynamics-frontier`.
-/

namespace SharpBounds

/-- Locked CrowdSharp lemma specification for `lemma-erg-birkhoff-garsia-positive-part-step`. -/
def lemma_statement : Prop :=
  ∀ f m_prev m_next : ℝ, 0 < m_next → m_next ≤ f + max m_prev 0 → 0 ≤ f + max m_prev 0 - m_next

theorem target_lemma : lemma_statement := by
  intro f prev next _ h
  exact sub_nonneg.mpr h

end SharpBounds

namespace CrowdSharp.Lemmas

theorem target_lemma : SharpBounds.lemma_statement := SharpBounds.target_lemma
end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
