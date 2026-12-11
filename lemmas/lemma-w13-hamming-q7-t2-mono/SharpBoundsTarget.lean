import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.NormNum.NatFactorial
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

namespace CrowdSharp.Lemmas

/-- V_7(n, 2) Monotonicity -/
noncomputable def lemma_w13_hamming_q7_t2_mono_spec : Prop :=
  ∀ n : ℕ, (1 + (6 : ℝ) * (n : ℝ) + ((6 : ℝ) ^ 2) * ((Nat.choose n 2) : ℝ)) ≤ (1 + (6 : ℝ) * ((n + 1 : ℕ) : ℝ) + ((6 : ℝ) ^ 2) * ((Nat.choose (n + 1) 2) : ℝ))

theorem target_lemma : lemma_w13_hamming_q7_t2_mono_spec := by
  intro n
  push_cast
  have h : (n.choose 2:ℝ) ≤ ((n+1).choose 2:ℝ) := by exact_mod_cast Nat.choose_le_succ n 2
  linarith

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
