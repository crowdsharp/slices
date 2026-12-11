import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Open Frontier Foundation Lemma — 1D Prototype |x| = max(x, −x) Certifies Lattice-Polynomial Representation in Dimension 1 (`lemma-pierce-birkhoff-abs-max-representation`):
    Certifies the canonical 1-dimensional continuous piecewise polynomial |x| as a finite sup of linear polynomials. -/
def lemma_pierce_birkhoff_abs_max_representation_spec : Prop :=
  ∀ (x : ℝ), |x| = max x (-x)

theorem target_lemma : lemma_pierce_birkhoff_abs_max_representation_spec := by
  intro x
  by_cases hx : 0 ≤ x
  · rw [abs_of_nonneg hx, max_eq_left (by linarith)]
  · rw [abs_of_neg (lt_of_not_ge hx), max_eq_right (by linarith)]

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
