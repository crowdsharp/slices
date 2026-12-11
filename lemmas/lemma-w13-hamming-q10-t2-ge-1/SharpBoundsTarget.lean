import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.NormNum.NatFactorial
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

namespace CrowdSharp.Lemmas

/-- V_10(n, 2) ≥ 1 -/
noncomputable def lemma_w13_hamming_q10_t2_ge_1_spec : Prop :=
  ∀ n : ℕ, 1 ≤ (1 + (9 : ℝ) * (n : ℝ) + ((9 : ℝ) ^ 2) * ((Nat.choose n 2) : ℝ))

theorem target_lemma : lemma_w13_hamming_q10_t2_ge_1_spec := by
  intro n
  have hn := Nat.cast_nonneg (α:=ℝ) n
  have hc := Nat.cast_nonneg (α:=ℝ) (n.choose 2)
  linarith

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
