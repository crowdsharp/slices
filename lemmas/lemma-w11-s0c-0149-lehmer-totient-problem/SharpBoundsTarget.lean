import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring


open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w11-s0c-0149-lehmer-totient-problem`) feeding `summit-lehmer-totient-problem` (Lehmer's Totient Problem (φ(n) | n − 1 ⇒ n Prime?)):
    Discrete Abel Summation-by-Parts & Partial-Sum Telescoping Identity (Stride κ = 21, Base m = 5) -/
def w11_s0c_0149_spec : Prop :=
  ∀ (N : ℕ) (A B : ℕ → ℝ),
    (∑ j ∈ Finset.range N, ((21 : ℝ) * ((A (j + 1) - A j) * B (j + 1) + A j * (B (j + 1) - B j)) + (5 : ℝ) * (A (j + 1) - A j))) =
      (21 : ℝ) * (A N * B N - A 0 * B 0) + (5 : ℝ) * (A N - A 0)

theorem target_lemma : w11_s0c_0149_spec := by
  intro N A B
  have h (j : ℕ) :
      (21 : ℝ)*((A (j+1)-A j)*B (j+1)+A j*(B (j+1)-B j))+5*(A (j+1)-A j) =
        21*(A (j+1)*B (j+1)-A j*B j)+5*(A (j+1)-A j) := by ring
  simp_rw [h]
  rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,
      Finset.sum_range_sub (fun j => A j * B j), Finset.sum_range_sub]

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
