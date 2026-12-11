import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Tactic.NormNum.NatFactorial
import Mathlib.Tactic.NormNum

namespace CrowdSharp.Lemmas

/-- C(5n,n) ≥ 1 -/
noncomputable def lemma_w16_binom_5n_n_ge_1_spec : Prop :=
  ∀ n : ℕ, 1 ≤ ((Nat.choose (5 * n) n) : ℝ)

theorem target_lemma : lemma_w16_binom_5n_n_ge_1_spec := by
  intro n
  have hp : 0 < (5*n).choose n := Nat.choose_pos (by omega)
  exact_mod_cast (show 1 ≤ (5*n).choose n by omega)

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
