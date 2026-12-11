import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring


open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w10-s0b-0110-busy-beaver-ackermann-goodstein`) feeding `summit-busy-beaver-ackermann-goodstein` (Busy Beaver BB(1..5), Ackermann & Goodstein Computability Summit):
    Discrete Energy Difference-of-Squares Telescoping Lemma (Scale 29, Offset 4) -/
def w10_s0b_0110_spec : Prop :=
  ∀ (N : ℕ) (u : ℕ → ℝ),
    (∑ j ∈ Finset.range N, (29 : ℝ) * (u (j + 1) - u j) * (u (j + 1) + u j + (8 : ℝ))) =
      (29 : ℝ) * ((u N) ^ 2 - (u 0) ^ 2 + (8 : ℝ) * (u N - u 0))

theorem target_lemma : w10_s0b_0110_spec := by
  intro N u
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih]
    ring

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
