import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.NormNum.NatFactorial
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

namespace CrowdSharp.Lemmas

/-- V_2(n,3) ≥ 1 -/
noncomputable def lemma_w16_hamming_q2_t3_ge_1_spec : Prop :=
  ∀ n : ℕ, 1 ≤ (1 + (1 : ℝ) * (n : ℝ) + ((1 : ℝ) ^ 2) * ((Nat.choose n 2) : ℝ) + ((1 : ℝ) ^ 3) * ((Nat.choose n 3) : ℝ))

theorem target_lemma : lemma_w16_hamming_q2_t3_ge_1_spec := by
  intro n
  have h₁ := Nat.cast_nonneg (α:=ℝ) n
  have h₂ := Nat.cast_nonneg (α:=ℝ) (n.choose 2)
  have h₃ := Nat.cast_nonneg (α:=ℝ) (n.choose 3)
  linarith

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
