import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Clarke Pivot Payment Nonnegativity & Ex-Post Individual Rationality (`lemma-vcg-clarke-pivot-nonneg`): Standalone Clarke-pivot lemma proving VCG charges no subsidies (p_i ≥ 0) and guarantees nonnegative utility (u_i ≥ 0) for truthful bidders. -/
def lemma_vcg_clarke_pivot_nonneg_spec : Prop :=
  ∀ (vi_star vi_alt others_star others_max : ℝ),
    0 ≤ vi_alt →
    others_star ≤ others_max →
    vi_alt + others_max ≤ vi_star + others_star →
    0 ≤ (others_max - others_star) ∧ (others_max - others_star) ≤ vi_star

theorem target_lemma : lemma_vcg_clarke_pivot_nonneg_spec := by
  intro t a s m ha hs ht
  constructor <;> linarith

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
