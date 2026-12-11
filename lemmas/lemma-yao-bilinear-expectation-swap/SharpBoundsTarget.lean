/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lemmas/spec_lemma_yao_bilinear_expectation_swap/ -/

import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Ring.Finset

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Yao Bilinear Expectation Fubini Identity ∑_a p_a (∑_x μ_x C_{a,x}) = ∑_x μ_x (∑_a p_a C_{a,x}) (`lemma-yao-bilinear-expectation-swap`): Exact finite Fubini bilinear interchange equating randomized-algorithm average cost against distributional average cost. -/
def lemma_yao_bilinear_expectation_swap_spec : Prop :=
  ∀ (A X : ℕ) (cost : Fin A → Fin X → ℝ) (p : Fin A → ℝ) (μ : Fin X → ℝ),
    (∑ a : Fin A, p a * (∑ x : Fin X, μ x * cost a x)) =
      (∑ x : Fin X, μ x * (∑ a : Fin A, p a * cost a x))

private theorem swapAverage {A X : ℕ} (cost : Fin A → Fin X → ℝ)
    (p : Fin A → ℝ) (μ : Fin X → ℝ) :
    (∑ a, p a * (∑ x, μ x * cost a x)) = ∑ x, μ x * (∑ a, p a * cost a x) := by
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun a _ => by ring

theorem target_lemma : lemma_yao_bilinear_expectation_swap_spec := by
  intro A X cost p μ
  exact swapAverage cost p μ

#print axioms target_lemma

end CrowdSharp.Lemmas
