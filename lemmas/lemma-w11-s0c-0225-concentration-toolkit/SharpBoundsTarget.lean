/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.w11_s0c_0225_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : w11_s0c_0225_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w11-s0c-0225-concentration-toolkit`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w11-s0c-0225-concentration-toolkit/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w11-s0c-0225-concentration-toolkit`) feeding `summit-concentration-toolkit` (Sub-Gaussian & Concentration Inequalities Toolkit (Hoeffding–Bernstein–Bennett)):
    Weighted Empirical Bias–Variance L² Decomposition Identity (Precision 11/7) -/
def w11_s0c_0225_spec : Prop :=
  ∀ (n : ℕ) (w x : Fin n → ℝ) (θ : ℝ),
    (∑ i : Fin n, w i) = 1 →
    ((11 : ℝ) / (7 : ℝ)) * (∑ i : Fin n, w i * (x i - θ) ^ 2) =
      ((11 : ℝ) / (7 : ℝ)) * (∑ i : Fin n, w i * (x i - (∑ j : Fin n, w j * x j)) ^ 2) +
      ((11 : ℝ) / (7 : ℝ)) * ((∑ j : Fin n, w j * x j) - θ) ^ 2

theorem target_lemma : w11_s0c_0225_spec := by
  intro n w x θ hw
  let m : ℝ := ∑ i, w i * x i
  have hcross : (∑ i, w i * (x i - m)) = 0 := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hw, one_mul]
    exact sub_self m
  have step (i : Fin n) : w i * (x i - θ)^2 =
      w i * (x i - m)^2 + (2*(m - θ)) * (w i*(x i - m)) + w i * (m - θ)^2 := by ring
  have heq : (∑ i, w i * (x i - θ)^2) = (∑ i, w i * (x i - m)^2) + (m - θ)^2 := by
    simp only [step, Finset.sum_add_distrib, ← Finset.mul_sum, hcross, mul_zero, add_zero]
    rw [← Finset.sum_mul, hw, one_mul]
  change (11/7 : ℝ) * (∑ i, w i * (x i - θ)^2) =
    (11/7 : ℝ) * (∑ i, w i * (x i - m)^2) + (11/7 : ℝ) * (m - θ)^2
  rw [heq, mul_add]

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
