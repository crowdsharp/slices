import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Classical ∀n Capstone Lemma — Lattice Rectangle m × n Verification (I = (m−1)(n−1), B = 2(m+n) ⇒ A = m n) (`lemma-w8-pick-lattice-rectangle`):
    Certifies Pick's formula for every axis-aligned m × n lattice rectangle. -/
def lemma_w8_pick_lattice_rectangle_spec : Prop :=
  ∀ (m n : ℝ), (m - 1) * (n - 1) + (2 * (m + n)) / 2 - 1 = m * n

end CrowdSharp.Lemmas

namespace CrowdSharp.Lemmas
theorem target_lemma : lemma_w8_pick_lattice_rectangle_spec := by
  intro m n
  ring
end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
