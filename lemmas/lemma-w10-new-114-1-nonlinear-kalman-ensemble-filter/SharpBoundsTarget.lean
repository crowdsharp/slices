/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.w10_new_114_1_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : w10_new_114_1_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w10-new-114-1-nonlinear-kalman-ensemble-filter`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w10-new-114-1-nonlinear-kalman-ensemble-filter/ (exclude .lake/) -/

import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.NormNum

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w10-new-114-1-nonlinear-kalman-ensemble-filter`) feeding `summit-w10-nonlinear-kalman-ensemble-filtering-stability-frontier` (Ensemble Kalman & Particle Filter Dimension-Free Contraction Constant Frontier):
    Weighted Mean-Square vs. Linear Sieve Sum Cauchy Deficit Lemma (Scale κ = 37, Shift m = 23) -/
def w10_new_114_1_spec : Prop :=
  ∀ (n : ℕ) (a : Fin n → ℝ),
    (37 : ℝ) * (∑ i : Fin n, (a i + (23 : ℝ))) ^ 2 ≤
      (37 : ℝ) * (n : ℝ) * (∑ i : Fin n, (a i + (23 : ℝ)) ^ 2)

theorem target_lemma : w10_new_114_1_spec := by
  intro n a
  have hs := Finset.sum_mul_sq_le_sq_mul_sq
    (Finset.univ : Finset (Fin n)) (fun _ => (1 : ℝ)) (fun i => a i + 23)
  have hb : (∑ i : Fin n, (a i + (23 : ℝ))) ^ 2 ≤
      (n : ℝ) * ∑ i : Fin n, (a i + (23 : ℝ)) ^ 2 := by
    simpa only [one_mul, one_pow, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one] using hs
  simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hb (by norm_num : (0 : ℝ) ≤ 37)

#print axioms target_lemma

end CrowdSharp.Lemmas
