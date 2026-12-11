import Mathlib.Algebra.Order.Group.Abs
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

namespace CrowdSharp.Lemmas

/-- Positivity preservation of the transference decomposition f = f_str + f_unf when Λ_k(f_str) > |error|. -/
def bridge_transference_decomp_spec : Prop :=
  ∀ (main err : ℝ), |err| < main → 0 < main + err

theorem target_lemma : bridge_transference_decomp_spec := by
  intro main err h
  linarith only [(abs_lt.mp h).1]

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
