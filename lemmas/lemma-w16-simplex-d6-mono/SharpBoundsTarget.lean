import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.NormNum.NatFactorial
import Mathlib.Tactic.NormNum

namespace CrowdSharp.Lemmas

/-- 6-Simplex Monotonicity -/
noncomputable def lemma_w16_simplex_d6_mono_spec : Prop :=
  ∀ n : ℕ, ((Nat.choose (n + 5) 6) : ℝ) ≤ ((Nat.choose ((n + 1) + 5) 6) : ℝ)

theorem target_lemma : lemma_w16_simplex_d6_mono_spec := by
  intro n
  exact_mod_cast Nat.choose_le_choose 6 (by omega : n+5 ≤ (n+1)+5)

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
