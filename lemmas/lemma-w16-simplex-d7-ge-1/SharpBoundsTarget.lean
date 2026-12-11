import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.NormNum.NatFactorial
import Mathlib.Tactic.NormNum

namespace CrowdSharp.Lemmas

/-- 7-Simplex ≥ 1 -/
noncomputable def lemma_w16_simplex_d7_ge_1_spec : Prop :=
  ∀ n : ℕ, 1 ≤ n → 1 ≤ ((Nat.choose (n + 6) 7) : ℝ)

theorem target_lemma : lemma_w16_simplex_d7_ge_1_spec := by
  intro n hn
  have h : 0 < (n+6).choose 7 := Nat.choose_pos (by omega)
  exact_mod_cast h

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
