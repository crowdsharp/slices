import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.NormNum.NatFactorial
import Mathlib.Tactic.NormNum

namespace CrowdSharp.Lemmas

/-- 7-Simplex Monotonicity -/
noncomputable def lemma_w16_simplex_d7_mono_spec : Prop :=
  ∀ n : ℕ, ((Nat.choose (n + 6) 7) : ℝ) ≤ ((Nat.choose ((n + 1) + 6) 7) : ℝ)

theorem target_lemma : lemma_w16_simplex_d7_mono_spec := by
  intro n
  exact_mod_cast Nat.choose_le_choose 7 (by omega : n+6 ≤ (n+1)+6)

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
