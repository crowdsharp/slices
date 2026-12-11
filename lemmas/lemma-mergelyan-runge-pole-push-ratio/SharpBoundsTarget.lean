import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Non-Mathlib Landmark Lemma — Runge Pole-Pushing Geometric-Series Convergence Condition (|z − a| / |b − a| < 1) (`lemma-mergelyan-runge-pole-push-ratio`):
    Certifies the geometric-series convergence ratio enabling pole shifting across connected components of ℂ \ K. -/
def lemma_mergelyan_runge_pole_push_ratio_spec : Prop :=
  ∀ (r R : ℝ), 0 ≤ r → r < R → r / R < 1

theorem target_lemma : lemma_mergelyan_runge_pole_push_ratio_spec := by
  intro r R hr hR
  exact (div_lt_one (hr.trans_lt hR)).2 hR

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
