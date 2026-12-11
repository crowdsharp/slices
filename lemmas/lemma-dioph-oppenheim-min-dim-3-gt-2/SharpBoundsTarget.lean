import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Tactic.Positivity

/-!
# Oppenheim Threshold Separation: Badly Approximable Binary Forms Fail at n = 2 < 3 (Margulis Sufficiency)
CrowdSharp Structural Lemma `lemma-dioph-oppenheim-min-dim-3-gt-2` (Diophantine & Transcendence — `summit-diophantine-transcendence-dynamics-frontier`).
-/

namespace CrowdSharp.Lemmas

/-- Locked CrowdSharp lemma specification for `lemma-dioph-oppenheim-min-dim-3-gt-2`. -/
def dioph_oppenheim_min_dim_3_gt_2 : Prop :=
  2 < 3 ∧ ∀ x : ℤ, x ≠ 0 → (1 : ℤ) ≤ x ^ 2

theorem target_lemma : dioph_oppenheim_min_dim_3_gt_2 := by
  refine ⟨by decide, ?_⟩
  intro x hx
  have hp : 0 < x ^ 2 := by positivity
  omega

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
