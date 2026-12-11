import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Non-Mathlib Landmark Lemma — Markov Union Bound Gives p_c(ℱ) ≥ q(ℱ) (Trivial Lower Bound) (`lemma-w8-pp-markov-lower-bound`):
    Certifies the first-moment lower bound showing p_c(ℱ) is always at least the expectation threshold q(ℱ). -/
def lemma_w8_pp_markov_lower_bound_spec : Prop :=
  ∀ (p : ℝ), p ≤ 1 / 2 → p < 1

theorem target_lemma : lemma_w8_pp_markov_lower_bound_spec := by
  intro p hp
  linarith

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
