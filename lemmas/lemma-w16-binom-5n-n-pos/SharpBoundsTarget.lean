import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Tactic.NormNum.NatFactorial
import Mathlib.Tactic.NormNum

namespace CrowdSharp.Lemmas

/-- C(5n,n) > 0 -/
noncomputable def lemma_w16_binom_5n_n_pos_spec : Prop :=
  ∀ n : ℕ, 0 < ((Nat.choose (5 * n) n) : ℝ)

theorem target_lemma : lemma_w16_binom_5n_n_pos_spec := by
  intro n
  have hp : 0 < (5*n).choose n := Nat.choose_pos (by omega)
  exact_mod_cast hp

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
