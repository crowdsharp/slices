/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.w11_s0c_1256_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : w11_s0c_1256_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w11-s0c-1256-massart-rademacher-learning`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w11-s0c-1256-massart-rademacher-learning/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w11-s0c-1256-massart-rademacher-learning`) feeding `summit-massart-rademacher-learning` (Massart's Finite-Class Rademacher Complexity Lemma (√(2 log N) · R)):
    Weighted Empirical Bias–Variance L² Decomposition Identity (Precision 10/2) -/
def w11_s0c_1256_spec : Prop :=
  ∀ (n : ℕ) (w x : Fin n → ℝ) (θ : ℝ),
    (∑ i : Fin n, w i) = 1 →
    ((10 : ℝ) / (2 : ℝ)) * (∑ i : Fin n, w i * (x i - θ) ^ 2) =
      ((10 : ℝ) / (2 : ℝ)) * (∑ i : Fin n, w i * (x i - (∑ j : Fin n, w j * x j)) ^ 2) +
      ((10 : ℝ) / (2 : ℝ)) * ((∑ j : Fin n, w j * x j) - θ) ^ 2

theorem target_lemma : w11_s0c_1256_spec := by
  intro n w x θ hw
  let μ := ∑ j, w j*x j
  change (10:ℝ)/2*(∑ i, w i*(x i-θ)^2) =
    10/2*(∑ i, w i*(x i-μ)^2)+10/2*(μ-θ)^2
  have hzero : (∑ i, w i*(x i-μ))=0 := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hw, one_mul]
    exact sub_self μ
  have he (i : Fin n) : w i*(x i-θ)^2 =
      w i*(x i-μ)^2+2*(μ-θ)*(w i*(x i-μ))+w i*(μ-θ)^2 := by ring
  simp_rw [he]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hzero, mul_zero, add_zero,
    ← Finset.sum_mul, hw, one_mul]
  ring

#print axioms target_lemma

end CrowdSharp.Lemmas
