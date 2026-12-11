import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

namespace CrowdSharp.Lemmas

/-- log₂(1!) = 0 -/
noncomputable def lemma_w13_sort_lb_n1_spec : Prop :=
  Real.log ((Nat.factorial 1) : ℝ) / Real.log 2 = 0

theorem target_lemma : lemma_w13_sort_lb_n1_spec := by
  unfold lemma_w13_sort_lb_n1_spec
  norm_num [Nat.factorial]

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
