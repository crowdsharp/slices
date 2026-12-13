import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring.Basic

set_option maxHeartbeats 400000

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w11-new-103-2-multivariate-cantelli-marshall-o`) feeding `summit-w11-multivariate-cantelli-marshall-olkin-cone-frontier` (Marshall–Olkin Multivariate Chebyshev–Cantelli Convex-Set Tail Frontier):
    Weighted Empirical Bias–Variance L² Decomposition Identity (Precision 17/17) -/
def w11_new_103_2_spec : Prop :=
  ∀ (n : ℕ) (w x : Fin n → ℝ) (θ : ℝ),
    (∑ i : Fin n, w i) = 1 →
    ((17 : ℝ) / (17 : ℝ)) * (∑ i : Fin n, w i * (x i - θ) ^ 2) =
      ((17 : ℝ) / (17 : ℝ)) * (∑ i : Fin n, w i * (x i - (∑ j : Fin n, w j * x j)) ^ 2) +
      ((17 : ℝ) / (17 : ℝ)) * ((∑ j : Fin n, w j * x j) - θ) ^ 2

private theorem shiftedMoment {n : ℕ} (w x : Fin n → ℝ) (a : ℝ) :
    (∑ i, w i * (x i - a)^2) =
      (∑ i, w i * (x i)^2) - (2*a)*(∑ i, w i*x i) + a^2*(∑ i, w i) := by
  calc
    _ = ∑ i, (w i*(x i)^2 - (2*a)*(w i*x i) + a^2*w i) := by
      exact Finset.sum_congr rfl (fun _ _ => by ring1)
    _ = _ := by simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum]

theorem target_lemma : w11_new_103_2_spec := by
  intro n w x θ hm
  let m : ℝ := ∑ i : Fin n, w i * x i
  change _ * (∑ i, w i * (x i - θ)^2) = _ * (∑ i, w i * (x i - m)^2) + _ * (m-θ)^2
  simp only [shiftedMoment, hm, mul_one]
  dsimp only [m]
  ring1

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
