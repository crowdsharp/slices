import Mathlib.Basic.Real.Basic
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.NormNum

namespace CrowdSharp.Lemmas

/-- v_13(n!) ≥ 0 -/
noncomputable def lemma_w13_v13_fact_nonneg_spec : Prop :=
  ∀ n : ℕ, (0 : ℝ) ≤ ((padicValNat 13 (Nat.factorial n)) : ℝ)

theorem target_lemma : lemma_w13_v13_fact_nonneg_spec := by
  intro n
  exact Nat.cast_nonneg _

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
