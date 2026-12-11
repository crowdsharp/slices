import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.NormNum.NatFactorial
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

namespace CrowdSharp.Lemmas

/-- V_3(n,3) ≤ 3^n -/
noncomputable def lemma_w16_hamming_q3_t3_le_qn_spec : Prop :=
  ∀ n : ℕ, 3 ≤ n → (1 + (2 : ℝ) * (n : ℝ) + ((2 : ℝ) ^ 2) * ((Nat.choose n 2) : ℝ) + ((2 : ℝ) ^ 3) * ((Nat.choose n 3) : ℝ)) ≤ (3 : ℝ) ^ n

theorem target_lemma : lemma_w16_hamming_q3_t3_le_qn_spec := by
  intro n hn
  clear hn
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [pow_succ (3:ℝ) n,Nat.choose_succ_succ n 2,Nat.choose_succ_succ n 1,Nat.choose_one_right]
    push_cast
    have h := Nat.cast_nonneg (α:=ℝ) (n.choose 3)
    linarith

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
