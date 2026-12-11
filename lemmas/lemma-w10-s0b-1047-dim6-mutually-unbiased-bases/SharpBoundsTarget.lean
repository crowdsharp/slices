import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith


open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w10-s0b-1047-dim6-mutually-unbiased-bases`) feeding `summit-dim6-mutually-unbiased-bases` (Zauner–Wootters Dimension-6 Mutually Unbiased Bases Conjecture (N_MUB(6) = 3)):
    Weighted Mean-Square vs. Linear Sieve Sum Cauchy Deficit Lemma (Scale κ = 23, Shift m = 4) -/
def w10_s0b_1047_spec : Prop :=
  ∀ (n : ℕ) (a : Fin n → ℝ),
    (23 : ℝ) * (∑ i : Fin n, (a i + (4 : ℝ))) ^ 2 ≤
      (23 : ℝ) * (n : ℝ) * (∑ i : Fin n, (a i + (4 : ℝ)) ^ 2)

theorem target_lemma : w10_s0b_1047_spec := by
  intro n a
  have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n))
    (fun i => a i + 4) (fun _ => (1:ℝ))
  simp at h
  nlinarith only [h]

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
