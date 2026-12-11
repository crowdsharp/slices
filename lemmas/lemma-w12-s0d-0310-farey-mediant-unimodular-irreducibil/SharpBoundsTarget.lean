import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w12-s0d-0310-farey-mediant-unimodular-irreducibil`) feeding `summit-farey-mediant-unimodular-irreducibility` (Farey Sequence Neighbor Unimodularity & Mediant Irreducibility (b c − a d = 1 ⟹ gcd(a + c, b + d) = 1)):
    Discrete Second-Order Difference Boundary Telescoping Identity (Weights (24, 9)) -/
def w12_s0d_0310_spec : Prop :=
  ∀ (N : ℕ) (f : ℕ → ℝ),
    (∑ j ∈ Finset.range N, ((24 : ℝ) * (f (j + 2) - (2 : ℝ) * f (j + 1) + f j) + (9 : ℝ) * (f (j + 1) - f j))) =
      (24 : ℝ) * ((f (N + 1) - f N) - (f 1 - f 0)) + (9 : ℝ) * (f N - f 0)

theorem target_lemma : w12_s0d_0310_spec := by
  intro N f
  induction N with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    ring

#print axioms target_lemma

end CrowdSharp.Lemmas
