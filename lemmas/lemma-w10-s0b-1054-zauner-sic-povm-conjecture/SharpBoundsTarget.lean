import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith


open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w10-s0b-1054-zauner-sic-povm-conjecture`) feeding `summit-zauner-sic-povm-conjecture` (Zauner's d²-Line SIC-POVM Complex Equiangular Lines Conjecture in All Dimensions ℂ^d):
    Weighted Mean-Square vs. Linear Sieve Sum Cauchy Deficit Lemma (Scale κ = 30, Shift m = 4) -/
def w10_s0b_1054_spec : Prop :=
  ∀ (n : ℕ) (a : Fin n → ℝ),
    (30 : ℝ) * (∑ i : Fin n, (a i + (4 : ℝ))) ^ 2 ≤
      (30 : ℝ) * (n : ℝ) * (∑ i : Fin n, (a i + (4 : ℝ)) ^ 2)

theorem target_lemma : w10_s0b_1054_spec := by
  intro n a
  have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n))
    (fun i => a i + 4) (fun _ => (1:ℝ))
  simp at h
  nlinarith only [h]

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
