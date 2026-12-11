import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.NormNum.NatFactorial
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

namespace CrowdSharp.Lemmas

/-- Sum n=0 = 0 -/
noncomputable def lemma_w16_binom_sq_k2_n0_spec : Prop :=
  ∑ k ∈ Finset.range 1, ((k : ℝ) ^ 2) * (((Nat.choose 0 k) : ℝ) ^ 2) = 0

theorem target_lemma : lemma_w16_binom_sq_k2_n0_spec := by
  unfold lemma_w16_binom_sq_k2_n0_spec
  have h : Finset.range 1 = {0} := by decide
  rw [h]
  norm_num [Nat.choose_eq_descFactorial_div_factorial]

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
