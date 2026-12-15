import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w11-s0c-1185-w16-cantelli-c4-asymp`) feeding `summit-w16-cantelli-c4-asymp` (Scaled Cantelli Tail 1/(1 + 4k²) Asymptotic Horizon Summit):
    Weighted Empirical Bias–Variance L² Decomposition Identity (Precision 25/29) -/
def w11_s0c_1185_spec : Prop :=
  ∀ (n : ℕ) (w x : Fin n → ℝ) (θ : ℝ),
    (∑ i : Fin n, w i) = 1 →
    ((25 : ℝ) / (29 : ℝ)) * (∑ i : Fin n, w i * (x i - θ) ^ 2) =
      ((25 : ℝ) / (29 : ℝ)) * (∑ i : Fin n, w i * (x i - (∑ j : Fin n, w j * x j)) ^ 2) +
      ((25 : ℝ) / (29 : ℝ)) * ((∑ j : Fin n, w j * x j) - θ) ^ 2

end CrowdSharp.Lemmas

namespace CrowdSharp.Lemmas


private theorem weightedSquares (n : ℕ) (w x : Fin n → ℝ) (θ : ℝ) (hw : (∑ i, w i) = 1) :
    (∑ i, w i * (x i - θ)^2) =
      (∑ i, w i * (x i - (∑ j, w j * x j))^2) + ((∑ j, w j*x j)-θ)^2 := by
  let μ : ℝ := ∑ j, w j * x j
  change (∑ i, w i*(x i-θ)^2) = (∑ i, w i*(x i-μ)^2) + (μ-θ)^2
  calc
    _ = ∑ i, (w i*(x i-μ)^2 + (2*(μ-θ))*(w i*x i) + w i*(θ^2-μ^2)) := by
      exact Finset.sum_congr rfl (fun i _ => by ring)
    _ = _ := by
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, hw]
      change (∑ i, w i*(x i-μ)^2) + (2*(μ-θ))*μ + 1*(θ^2-μ^2) = _
      ring

theorem target_lemma : w11_s0c_1185_spec := by
  intro n w x θ hw
  rw [weightedSquares n w x θ hw]
  ring

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
