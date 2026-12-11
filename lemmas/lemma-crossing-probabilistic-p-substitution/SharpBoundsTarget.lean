import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Non-Mathlib Landmark Lemma — Probabilistic Crossing Bound at Optimal Sampling Probability p = 4n / e (`lemma-crossing-probabilistic-p-substitution`):
    Proves the exact algebraic identity yielding 1/64 when substituting p = 4n/e into p^2 e − 3 p n ≤ p^4 cr. -/
def lemma_crossing_probabilistic_p_substitution_spec : Prop :=
  ∀ (n e : ℝ), 0 < n → 4 * n ≤ e →
    let p := 4 * n / e
    (p ^ 2 * e - 3 * p * n) / p ^ 4 = e ^ 3 / (64 * n ^ 2)

theorem target_lemma : lemma_crossing_probabilistic_p_substitution_spec := by
  intro n e hn he
  have ep : 0 < e := by linarith
  have en := ep.ne'
  have nn := hn.ne'
  dsimp
  field_simp [en,nn] <;> ring

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
