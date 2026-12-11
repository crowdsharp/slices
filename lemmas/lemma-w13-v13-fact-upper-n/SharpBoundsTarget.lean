import Mathlib.Basic.Real.Basic
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.NormNum

namespace CrowdSharp.Lemmas

/-- v_13(n!) ≤ n -/
noncomputable def lemma_w13_v13_fact_upper_n_spec : Prop :=
  ∀ n : ℕ, ((padicValNat 13 (Nat.factorial n)) : ℝ) ≤ (n : ℝ)

theorem target_lemma : lemma_w13_v13_fact_upper_n_spec := by
  intro n
  letI : Fact (Nat.Prime 13) := ⟨by norm_num⟩
  rw [Nat.padicValNat_def]
  exact_mod_cast multiplicity_factorial_le 13 n

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
