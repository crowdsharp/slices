import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring


open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w12-s0d-0711-additive-sumsets-cauchy-davenport`) feeding `summit-additive-sumsets-cauchy-davenport` (Additive Combinatorics Core Summit (Sumsets |A+B| ≥ |A|+|B|-1 & Cauchy–Davenport)):
    Discrete Second-Order Difference Boundary Telescoping Identity (Weights (15, 19)) -/
def w12_s0d_0711_spec : Prop :=
  ∀ (N : ℕ) (f : ℕ → ℝ),
    (∑ j ∈ Finset.range N, ((15 : ℝ) * (f (j + 2) - (2 : ℝ) * f (j + 1) + f j) + (19 : ℝ) * (f (j + 1) - f j))) =
      (15 : ℝ) * ((f (N + 1) - f N) - (f 1 - f 0)) + (19 : ℝ) * (f N - f 0)

theorem target_lemma : w12_s0d_0711_spec := by
  intro N f
  have h (j : ℕ) : f (j+2)-2*f (j+1)+f j = (f (j+1+1)-f (j+1))-(f (j+1)-f j) := by ring
  simp_rw [h,Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_range_sub]
  rw [Finset.sum_range_sub (fun j => f (j+1)-f j)]

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
