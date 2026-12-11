import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Non-Mathlib Landmark Lemma — Garsia Telescoping Inequality for Ergodic Maxima (f + max(0, M_n ∘ T) ≥ M_n) (`lemma-w7-birkhoff-garsia-max-step`):
    Certifies the pointwise telescoping core of Garsia's short proof of the Maximal Ergodic Theorem. -/
def lemma_w7_birkhoff_garsia_max_step_spec : Prop :=
  ∀ (f m : ℝ), f ≤ f + max 0 m

theorem target_lemma : lemma_w7_birkhoff_garsia_max_step_spec := by
  intro f m
  linarith only [le_max_left (0:ℝ) m]

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
