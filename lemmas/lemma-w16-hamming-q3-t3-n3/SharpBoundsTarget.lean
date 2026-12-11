import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.NormNum.NatFactorial
import Mathlib.Tactic.NormNum

namespace CrowdSharp.Lemmas

/-- V_3(3,3) = 3^3 -/
noncomputable def lemma_w16_hamming_q3_t3_n3_spec : Prop :=
  1 + (2 : ℝ) * 3 + ((2 : ℝ) ^ 2) * ((Nat.choose 3 2) : ℝ) + ((2 : ℝ) ^ 3) * ((Nat.choose 3 3) : ℝ) = (3 : ℝ) ^ 3

theorem target_lemma : lemma_w16_hamming_q3_t3_n3_spec := by
  unfold lemma_w16_hamming_q3_t3_n3_spec
  norm_num [Nat.choose_eq_descFactorial_div_factorial]

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
