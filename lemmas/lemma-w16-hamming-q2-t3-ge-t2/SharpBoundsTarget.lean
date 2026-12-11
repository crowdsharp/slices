import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.NormNum.NatFactorial
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

namespace CrowdSharp.Lemmas

/-- V_2(n,3) ≥ V_2(n,2) -/
noncomputable def lemma_w16_hamming_q2_t3_ge_t2_spec : Prop :=
  ∀ n : ℕ, (1 + (1 : ℝ) * (n : ℝ) + ((1 : ℝ) ^ 2) * ((Nat.choose n 2) : ℝ)) ≤ (1 + (1 : ℝ) * (n : ℝ) + ((1 : ℝ) ^ 2) * ((Nat.choose n 2) : ℝ) + ((1 : ℝ) ^ 3) * ((Nat.choose n 3) : ℝ))

theorem target_lemma : lemma_w16_hamming_q2_t3_ge_t2_spec := by
  intro n
  exact le_add_of_nonneg_right (by positivity)

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
