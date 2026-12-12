import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring


open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w10-s0b-0063-cauchy-enestrom-gauss-lucas`) feeding `summit-cauchy-enestrom-gauss-lucas` (Cauchy, Fujiwara, Eneström–Kakeya, Gauss–Lucas & Samuelson):
    Discrete Energy Difference-of-Squares Telescoping Lemma (Scale 23, Offset 3) -/
def w10_s0b_0063_spec : Prop :=
  ∀ (N : ℕ) (u : ℕ → ℝ),
    (∑ j ∈ Finset.range N, (23 : ℝ) * (u (j + 1) - u j) * (u (j + 1) + u j + (6 : ℝ))) =
      (23 : ℝ) * ((u N) ^ 2 - (u 0) ^ 2 + (6 : ℝ) * (u N - u 0))

theorem target_lemma : w10_s0b_0063_spec := by
  intro N u
  induction N with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ,ih]
    ring

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
