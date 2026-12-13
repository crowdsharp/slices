import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w11-s0c-0776-w13-cantelli-tail-mid`) feeding `summit-w13-cantelli-tail-mid` (Cantelli Tail Bounds Mid-Scale Envelope Summit):
    Weighted Empirical Bias–Variance L² Decomposition Identity (Precision 3/20) -/
def w11_s0c_0776_spec : Prop :=
  ∀ (n : ℕ) (w x : Fin n → ℝ) (θ : ℝ),
    (∑ i : Fin n, w i) = 1 →
    ((3 : ℝ) / (20 : ℝ)) * (∑ i : Fin n, w i * (x i - θ) ^ 2) =
      ((3 : ℝ) / (20 : ℝ)) * (∑ i : Fin n, w i * (x i - (∑ j : Fin n, w j * x j)) ^ 2) +
      ((3 : ℝ) / (20 : ℝ)) * ((∑ j : Fin n, w j * x j) - θ) ^ 2

end CrowdSharp.Lemmas

namespace CrowdSharp.Lemmas
private theorem weightedSquares (n : ℕ) (w x : Fin n → ℝ) (θ : ℝ) (hw : (∑ i, w i) = 1) :
    (∑ i, w i * (x i - θ)^2) =
      (∑ i, w i * (x i - (∑ j, w j * x j))^2) + ((∑ j, w j*x j)-θ)^2 := by
  let μ : ℝ := ∑ j, w j * x j
  change (∑ i, w i*(x i-θ)^2) = (∑ i, w i*(x i-μ)^2) + (μ-θ)^2
  calc
    _ = ∑ i, (w i*(x i-μ)^2 + (2*(μ-θ))*(w i*x i) + w i*(θ^2-μ^2)) := by
      apply Finset.sum_congr rfl
      intro i hi
      ring
    _ = _ := by
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, hw]
      change (∑ i, w i*(x i-μ)^2) + (2*(μ-θ))*μ + 1*(θ^2-μ^2) = _
      ring

theorem target_lemma : w11_s0c_0776_spec := by
  intro n w x θ hw
  rw [weightedSquares n w x θ hw]
  ring
end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
