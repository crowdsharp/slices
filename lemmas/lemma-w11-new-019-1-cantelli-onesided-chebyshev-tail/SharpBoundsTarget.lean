import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring.Basic

set_option maxHeartbeats 400000

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w11-new-019-1-cantelli-onesided-chebyshev-tail`) feeding `summit-w11-cantelli-onesided-chebyshev-tail-t9` (Cantelli All-n One-Sided Chebyshev Tail Probability Theorem at Threshold t = 9σ):
    Weighted Empirical Bias–Variance L² Decomposition Identity (Precision 22/11) -/
def w11_new_019_1_spec : Prop :=
  ∀ (n : ℕ) (w x : Fin n → ℝ) (θ : ℝ),
    (∑ i : Fin n, w i) = 1 →
    ((22 : ℝ) / (11 : ℝ)) * (∑ i : Fin n, w i * (x i - θ) ^ 2) =
      ((22 : ℝ) / (11 : ℝ)) * (∑ i : Fin n, w i * (x i - (∑ j : Fin n, w j * x j)) ^ 2) +
      ((22 : ℝ) / (11 : ℝ)) * ((∑ j : Fin n, w j * x j) - θ) ^ 2

private theorem shiftedMoment {n : ℕ} (w x : Fin n → ℝ) (a : ℝ) :
    (∑ i, w i * (x i - a)^2) =
      (∑ i, w i * (x i)^2) - (2*a)*(∑ i, w i*x i) + a^2*(∑ i, w i) := by
  calc
    _ = ∑ i, (w i*(x i)^2 - (2*a)*(w i*x i) + a^2*w i) := by
      exact Finset.sum_congr rfl (fun _ _ => by ring1)
    _ = _ := by simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum]

theorem target_lemma : w11_new_019_1_spec := by
  intro n w x θ hm
  let m : ℝ := ∑ i : Fin n, w i * x i
  change _ * (∑ i, w i * (x i - θ)^2) = _ * (∑ i, w i * (x i - m)^2) + _ * (m-θ)^2
  simp only [shiftedMoment, hm, mul_one]
  dsimp only [m]
  ring1

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
