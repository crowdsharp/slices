import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w12-s0d-0166-prouhet-tarry-escott-ideal-powers`) feeding `summit-prouhet-tarry-escott-ideal-powers` (Prouhet–Tarry–Escott Ideal Equal-Sums-of-Like-Powers Problem (Order n = 11 & All Orders)):
    Discrete Second-Order Difference Boundary Telescoping Identity (Weights (3, 6)) -/
def w12_s0d_0166_spec : Prop :=
  ∀ (N : ℕ) (f : ℕ → ℝ),
    (∑ j ∈ Finset.range N, ((3 : ℝ) * (f (j + 2) - (2 : ℝ) * f (j + 1) + f j) + (6 : ℝ) * (f (j + 1) - f j))) =
      (3 : ℝ) * ((f (N + 1) - f N) - (f 1 - f 0)) + (6 : ℝ) * (f N - f 0)

theorem target_lemma : w12_s0d_0166_spec := by
  intro N f
  induction N with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    ring

#print axioms target_lemma
end CrowdSharp.Lemmas
