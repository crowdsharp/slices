import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Logistic Map Fixed-Point Pitchfork/Flip Bifurcation at r = 3 (f_r(x*) = x* at x* = 1 − 1/r has Multiplier f'_r(x*) = 2 − r = −1 at r = 3!)
CrowdSharp Stage 0 structural lemma `lemma-erg-logistic-period-doubling-onset-r3` feeding `summit-dynamical-stability-chaos`.
-/

namespace SharpBounds

/-- Locked CrowdSharp lemma specification for `lemma-erg-logistic-period-doubling-onset-r3`. -/
def lemma_statement : Prop :=
  ∀ r : ℝ, r ≠ 0 → r - 2 * r * (1 - 1 / r) = 2 - r ∧ (2 - (3 : ℝ) = -1)

theorem target_lemma : lemma_statement := by
  intro r hr
  refine ⟨?_,by norm_num⟩
  field_simp [hr] <;> ring

end SharpBounds

namespace CrowdSharp.Lemmas

theorem target_lemma : SharpBounds.lemma_statement := SharpBounds.target_lemma

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
