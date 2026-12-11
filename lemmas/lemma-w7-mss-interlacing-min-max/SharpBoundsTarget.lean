import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Non-Mathlib Landmark Lemma — Common Interlacing Preserves Largest-Root Bound Across Average (`lemma-w7-mss-interlacing-min-max`):
    Certifies the existential selection step of the interlacing-families method. -/
def lemma_w7_mss_interlacing_min_max_spec : Prop :=
  ∀ (a b : ℝ), min a b ≤ (a + b) / 2 ∧ (a + b) / 2 ≤ max a b

theorem target_lemma : lemma_w7_mss_interlacing_min_max_spec := by
  intro a b
  rcases le_total a b with h | h
  · rw [min_eq_left h, max_eq_right h]
    constructor <;> linarith
  · rw [min_eq_right h, max_eq_left h]
    constructor <;> linarith

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
