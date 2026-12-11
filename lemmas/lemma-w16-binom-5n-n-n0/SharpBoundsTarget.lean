import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Tactic.NormNum.NatFactorial
import Mathlib.Tactic.NormNum

namespace CrowdSharp.Lemmas

/-- C(0,0) = 1 -/
noncomputable def lemma_w16_binom_5n_n_n0_spec : Prop :=
  ((Nat.choose 0 0) : ℝ) = 1

theorem target_lemma : lemma_w16_binom_5n_n_n0_spec := by
  unfold lemma_w16_binom_5n_n_n0_spec
  norm_num [Nat.choose_eq_descFactorial_div_factorial]

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
