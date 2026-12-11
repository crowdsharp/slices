import Mathlib.Algebra.Ring.Nat
import Mathlib.Tactic.Ring

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Open Frontier Foundation Lemma — Interval Between Consecutive Squares Has Width 2n + 1 (`lemma-w8-legendre-square-gap-width`):
    Certifies that the interval (n², (n+1)²) has length ~ 2 √x, sitting right at the x^{1/2} RH barrier. -/
def lemma_w8_legendre_square_gap_width_spec : Prop :=
  ∀ (n : ℕ), (n + 1) ^ 2 - n ^ 2 = 2 * n + 1

theorem target_lemma : lemma_w8_legendre_square_gap_width_spec := by
  intro n
  rw [show (n + 1) ^ 2 = n ^ 2 + (2 * n + 1) by ring]
  omega

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
