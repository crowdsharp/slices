import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.NormNum.NatFactorial

namespace CrowdSharp.Lemmas

/-- Johnson Graph J(n, 3) Edge Count at n=5 -/
noncomputable def lemma_w13_johnson_k3_edges_next_spec : Prop :=
  ((3 : ℝ) * ((5 : ℝ) - 3) * ((Nat.choose 5 3) : ℝ) / 2) = (30 : ℝ)

theorem target_lemma : lemma_w13_johnson_k3_edges_next_spec := by
  unfold lemma_w13_johnson_k3_edges_next_spec
  norm_num [Nat.choose_eq_descFactorial_div_factorial]

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
