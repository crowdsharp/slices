import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.NormNum.NatFactorial
import Mathlib.Tactic.NormNum

namespace CrowdSharp.Lemmas

/-- 6-Simplex ≥ 1 -/
noncomputable def lemma_w16_simplex_d6_ge_1_spec : Prop :=
  ∀ n : ℕ, 1 ≤ n → 1 ≤ ((Nat.choose (n + 5) 6) : ℝ)

theorem target_lemma : lemma_w16_simplex_d6_ge_1_spec := by
  intro n hn
  have h : 0 < (n+5).choose 6 := Nat.choose_pos (by omega)
  exact_mod_cast h

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
