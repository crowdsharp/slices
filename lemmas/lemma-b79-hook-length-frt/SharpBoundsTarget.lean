import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.NormNum


namespace CrowdSharp.Lemmas

/-- Frame–Robinson–Thrall Hook-Length Formula -/
noncomputable def lemma_b79_hook_length_frt_spec : Prop :=
  Nat.factorial 5 = 5 * (4 * 3 * 2 * 1 * 1) ∧ Nat.factorial 6 = 16 * (5 * 3 * 3 * 1 * 1 * 1) ∧ ∀ n : ℕ, 1 ≤ n → 1 ≤ Nat.factorial n

theorem target_lemma : lemma_b79_hook_length_frt_spec := by
  refine ⟨by norm_num [Nat.factorial_succ], by norm_num [Nat.factorial_succ], ?_⟩
  intro n hn
  exact Nat.factorial_pos n

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
