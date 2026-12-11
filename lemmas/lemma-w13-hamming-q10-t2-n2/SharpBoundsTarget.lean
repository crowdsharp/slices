import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.NormNum.NatFactorial
import Mathlib.Tactic.NormNum

namespace CrowdSharp.Lemmas

/-- V_10(2, 2) = 10^2 -/
noncomputable def lemma_w13_hamming_q10_t2_n2_spec : Prop :=
  1 + (9 : ℝ) * (2 : ℝ) + ((9 : ℝ) ^ 2) * ((Nat.choose 2 2) : ℝ) = (10 : ℝ) ^ 2

theorem target_lemma : lemma_w13_hamming_q10_t2_n2_spec := by
  unfold lemma_w13_hamming_q10_t2_n2_spec
  norm_num [Nat.choose_eq_descFactorial_div_factorial]

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
