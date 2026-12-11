import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.NormNum.NatFactorial
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

namespace CrowdSharp.Lemmas

/-- Sum n=1 = 1 -/
noncomputable def lemma_w16_binom_sq_k3_n1_spec : Prop :=
  ∑ k ∈ Finset.range 2, ((k : ℝ) ^ 3) * (((Nat.choose 1 k) : ℝ) ^ 2) = 1

theorem target_lemma : lemma_w16_binom_sq_k3_n1_spec := by
  unfold lemma_w16_binom_sq_k3_n1_spec
  have h : Finset.range 2 = {0,1} := by decide
  rw [h]
  norm_num [Nat.choose_eq_descFactorial_div_factorial]

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
