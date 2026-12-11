import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith


open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w10-s0b-0067-explicit-chebyshev-mertens`) feeding `summit-explicit-chebyshev-mertens` (Explicit Chebyshev–Bertrand–Legendre Prime Architecture):
    Weighted Mean-Square vs. Linear Sieve Sum Cauchy Deficit Lemma (Scale κ = 27, Shift m = 3) -/
def w10_s0b_0067_spec : Prop :=
  ∀ (n : ℕ) (a : Fin n → ℝ),
    (27 : ℝ) * (∑ i : Fin n, (a i + (3 : ℝ))) ^ 2 ≤
      (27 : ℝ) * (n : ℝ) * (∑ i : Fin n, (a i + (3 : ℝ)) ^ 2)

theorem target_lemma : w10_s0b_0067_spec := by
  intro n a
  have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n))
    (fun i => a i + 3) (fun _ => (1:ℝ))
  simp at h
  nlinarith only [h]

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
