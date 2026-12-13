/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.w10_s0b_1087_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : w10_s0b_1087_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w10-s0b-1087-dynamic-optimality-splay-trees`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w10-s0b-1087-dynamic-optimality-splay-trees/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Positivity

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w10-s0b-1087-dynamic-optimality-splay-trees`) feeding `summit-dynamic-optimality-splay-trees` (Sleator–Tarjan Dynamic Optimality Conjecture for Splay Trees (Wilber Geometric Access-Set Formulation)):
    Weighted Symmetric Triangular-to-Quadratic Likelihood Identity (Parameters (22, 5)) -/
def w10_s0b_1087_spec : Prop :=
  ∀ (n : ℕ) (u v : Fin n → ℝ),
    (∀ i : Fin n, 0 ≤ u i ∧ 0 ≤ v i) →
    (∑ i : Fin n, ((22 : ℝ) * u i - (5 : ℝ) * v i) ^ 2) ≤
      (∑ i : Fin n, ((22 : ℝ) * u i + (5 : ℝ) * v i) * |(22 : ℝ) * u i - (5 : ℝ) * v i|)

theorem target_lemma : w10_s0b_1087_spec := by
  intro n u v h
  apply Finset.sum_le_sum
  intro i _
  have hu : 0 ≤ (22:ℝ)*u i := mul_nonneg (by positivity) (h i).1
  have hv : 0 ≤ (5:ℝ)*v i := mul_nonneg (by positivity) (h i).2
  have hab : |(22:ℝ)*u i - (5:ℝ)*v i| ≤ (22:ℝ)*u i + (5:ℝ)*v i := by
    simpa only [sub_eq_add_neg, abs_neg, abs_of_nonneg hu, abs_of_nonneg hv] using
      abs_add_le ((22:ℝ)*u i) (-((5:ℝ)*v i))
  have hmul := mul_le_mul_of_nonneg_right hab (abs_nonneg ((22:ℝ)*u i - (5:ℝ)*v i))
  simpa only [← pow_two, sq_abs] using hmul

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
