import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Non-Mathlib Landmark Lemma — Positive Log-Concave Sequence Has No Strict Interior Valley (`lemma-w8-ahk-logconcave-implies-unimodal`):
    Certifies that strict decrease in a positive log-concave sequence persists, implying unimodality. -/
def lemma_w8_ahk_logconcave_implies_unimodal_spec : Prop :=
  ∀ (a b c : ℝ), 0 < a → 0 < b → 0 < c → a * c ≤ b ^ 2 → b < a → c < b

theorem target_lemma : lemma_w8_ahk_logconcave_implies_unimodal_spec := by
  intro a b c ha hb _ hac hba
  by_contra! hlo
  have hmul := mul_le_mul_of_nonneg_left hlo ha.le
  have hlt := mul_lt_mul_of_pos_right hba hb
  nlinarith only [hmul, hlt, hac]

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
