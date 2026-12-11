import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.NormNum.NatFactorial

namespace CrowdSharp.Lemmas

/-- Johnson Graph J(n, 4) Edge Count Base n=5 -/
noncomputable def lemma_w16_johnson_k4_edges_base_spec : Prop :=
  (2 * ((5 : ℝ) - 4) * ((Nat.choose 5 4) : ℝ)) = (10 : ℝ)

theorem target_lemma : lemma_w16_johnson_k4_edges_base_spec := by
  unfold lemma_w16_johnson_k4_edges_base_spec
  norm_num [Nat.choose_eq_descFactorial_div_factorial]

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
