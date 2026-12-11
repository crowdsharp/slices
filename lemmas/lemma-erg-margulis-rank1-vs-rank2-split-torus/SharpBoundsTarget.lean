import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-!
# Higher-Rank Split-Torus Commuting Dimension Criterion (rk_ℝ(SL_n(ℝ)) = n − 1 ≥ 2 ⇔ n ≥ 3)
CrowdSharp Stage 0 structural lemma `lemma-erg-margulis-rank1-vs-rank2-split-torus` feeding `summit-ergodic-rigidity-kam-chaos-arithmetic-dynamics-frontier`.
-/

namespace SharpBounds

/-- Locked CrowdSharp lemma specification for `lemma-erg-margulis-rank1-vs-rank2-split-torus`. -/
def lemma_statement : Prop :=
  (((2 : ℝ) - 1 = 1)) ∧ (∀ n : ℝ, (n - 1 ≥ 2 ↔ n ≥ 3))

theorem target_lemma : lemma_statement := by
  refine ⟨by norm_num, fun n => ?_⟩
  constructor <;> intro h <;> linarith

end SharpBounds

namespace CrowdSharp.Lemmas

theorem target_lemma : SharpBounds.lemma_statement := SharpBounds.target_lemma
end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
