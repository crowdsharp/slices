import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Algebra.Order.Group.Abs

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Non-Mathlib Landmark Lemma — Liouville's Exponent Equals 2 for Quadratic Irrationals (e.g. √2) (`lemma-w7-roth-liouville-quadratic`):
    Certifies the quadratic case |2q² − p²| ≥ 1 giving the exact exponent 2 for √2. -/
def lemma_w7_roth_liouville_quadratic_spec : Prop :=
  ∀ (p q : ℤ), q ≠ 0 → p ^ 2 ≠ 2 * q ^ 2 → (1 : ℤ) ≤ |2 * q ^ 2 - p ^ 2|

theorem target_lemma : lemma_w7_roth_liouville_quadratic_spec := by
  intro p q _ h
  have hpos : 0 < |2 * q ^ 2 - p ^ 2| := abs_pos.mpr (by omega)
  omega

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
