import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Non-Mathlib Landmark Lemma — Discrete Cheeger–Buser Spectral Sandwich Consistency (h ∈ [0, 1] ⟹ h²/2 ≤ 2h) (`lemma-buser-discrete-sandwich-consistent`):
    Verifies that the discrete Cheeger lower bound h²/2 and Buser/Alon–Milman upper bound 2h form a non-empty interval for all h ∈ [0, 1]. -/
def lemma_buser_discrete_sandwich_consistent_spec : Prop :=
  ∀ (h : ℝ), 0 ≤ h → h ≤ 1 → h ^ 2 / 2 ≤ 2 * h

theorem target_lemma : lemma_buser_discrete_sandwich_consistent_spec := by
  intro h h0 h1
  nlinarith only [mul_nonneg h0 (sub_nonneg.mpr h1),h0]

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
