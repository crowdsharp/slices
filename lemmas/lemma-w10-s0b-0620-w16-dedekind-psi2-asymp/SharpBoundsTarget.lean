import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w10-s0b-0620-w16-dedekind-psi2-asymp`) feeding `summit-w16-dedekind-psi2-asymp` (Generalized Dedekind ψ_2(n) Asymptotic Horizon Summit):
    Weighted Mean-Square vs. Linear Sieve Sum Cauchy Deficit Lemma (Scale κ = 6, Shift m = 17) -/
def w10_s0b_0620_spec : Prop :=
  ∀ (n : ℕ) (a : Fin n → ℝ),
    (6 : ℝ) * (∑ i : Fin n, (a i + (17 : ℝ))) ^ 2 ≤
      (6 : ℝ) * (n : ℝ) * (∑ i : Fin n, (a i + (17 : ℝ)) ^ 2)

end CrowdSharp.Lemmas

namespace CrowdSharp.Lemmas
theorem target_lemma : w10_s0b_0620_spec := by
  intro n a
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun i : Fin n => a i + (17 : ℝ)) (fun _ => (1 : ℝ))
  simp at h
  calc
    (6 : ℝ) * (∑ i : Fin n, (a i + 17)) ^ 2 ≤ 6 * ((∑ i : Fin n, (a i + 17) ^ 2) * (n : ℝ)) :=
      mul_le_mul_of_nonneg_left h (by norm_num)
    _ = 6 * (n : ℝ) * (∑ i : Fin n, (a i + 17) ^ 2) := by ring
end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
