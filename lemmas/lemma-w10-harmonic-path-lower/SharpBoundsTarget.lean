import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

namespace CrowdSharp.Lemmas

/-- Path Harmonic Index Linear Lower Bound H(P_n) ≥ (n-1)/2. -/
noncomputable def lemma_w10_harmonic_path_lower_spec : Prop :=
  ∀ n : ℕ, 3 ≤ n → ((n - 1 : ℕ) : ℝ) / 2 ≤ ((n - 3 : ℕ) : ℝ) / 2 + 4 / 3

theorem target_lemma : lemma_w10_harmonic_path_lower_spec := by
  intro n hn
  have hstep : n - 1 = (n - 3) + 2 := by omega
  rw [hstep, Nat.cast_add]
  norm_num <;> linarith

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
