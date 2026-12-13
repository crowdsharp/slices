import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w11-s0c-0954-w16-stirling2-k6-asymp`) feeding `summit-w16-stirling2-k6-asymp` (Stirling S(n, 6) Asymptotic Horizon Summit):
    Bipartite Incidence Row-Square vs. Total-Weight Cauchy Bound (Row Scale 9, Offset 24) -/
def w11_s0c_0954_spec : Prop :=
  ∀ (r c : ℕ) (M : Fin r → Fin c → ℝ),
    (∑ i : Fin r, ∑ j : Fin c, ((9 : ℝ) * M i j + (24 : ℝ))) ^ 2 ≤
      (r : ℝ) * (c : ℝ) * (∑ i : Fin r, ∑ j : Fin c, ((9 : ℝ) * M i j + (24 : ℝ)) ^ 2)

end CrowdSharp.Lemmas

namespace CrowdSharp.Lemmas
theorem target_lemma : w11_s0c_0954_spec := by
  intro r c M
  have cs (m : ℕ) (a : Fin m → ℝ) :
      (∑ i, a i) ^ 2 ≤ (m : ℝ) * ∑ i, (a i) ^ 2 := by
    simpa [mul_comm] using
      (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ a (fun _ => (1 : ℝ)))
  let a (i : Fin r) (j : Fin c) : ℝ := 9 * M i j + 24
  change (∑ i, ∑ j, a i j) ^ 2 ≤ (r : ℝ) * (c : ℝ) * (∑ i, ∑ j, (a i j) ^ 2)
  calc
    _ ≤ (r : ℝ) * ∑ i, (∑ j, a i j) ^ 2 := cs r _
    _ ≤ (r : ℝ) * ∑ i, (c : ℝ) * ∑ j, (a i j) ^ 2 := by
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      exact Finset.sum_le_sum fun i _ => cs c (a i)
    _ = _ := by simp only [← Finset.mul_sum, mul_assoc]
end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
