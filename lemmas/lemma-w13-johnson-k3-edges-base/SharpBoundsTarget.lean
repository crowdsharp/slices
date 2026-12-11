import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.NormNum.NatFactorial

namespace CrowdSharp.Lemmas

/-- Johnson Graph J(n, 3) Edge Count Base n=4 -/
noncomputable def lemma_w13_johnson_k3_edges_base_spec : Prop :=
  ((3 : ℝ) * ((4 : ℝ) - 3) * ((Nat.choose 4 3) : ℝ) / 2) = (6 : ℝ)

theorem target_lemma : lemma_w13_johnson_k3_edges_base_spec := by
  unfold lemma_w13_johnson_k3_edges_base_spec
  norm_num [Nat.choose_eq_descFactorial_div_factorial]

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
