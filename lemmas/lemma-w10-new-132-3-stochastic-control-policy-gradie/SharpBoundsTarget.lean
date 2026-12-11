/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.w10_new_132_3_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : w10_new_132_3_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w10-new-132-3-stochastic-control-policy-gradie`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w10-new-132-3-stochastic-control-policy-gradie/ (exclude .lake/) -/

import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.NormNum

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w10-new-132-3-stochastic-control-policy-gradie`) feeding `summit-w10-stochastic-control-policy-gradient-pl-rate-frontier` (Linear-Quadratic & Entropy-Regularized Policy Gradient Global Contraction Frontier):
    Weighted Mean-Square vs. Linear Sieve Sum Cauchy Deficit Lemma (Scale κ = 11, Shift m = 2) -/
def w10_new_132_3_spec : Prop :=
  ∀ (n : ℕ) (a : Fin n → ℝ),
    (11 : ℝ) * (∑ i : Fin n, (a i + (2 : ℝ))) ^ 2 ≤
      (11 : ℝ) * (n : ℝ) * (∑ i : Fin n, (a i + (2 : ℝ)) ^ 2)

theorem target_lemma : w10_new_132_3_spec := by
  intro n a
  have hs := Finset.sum_mul_sq_le_sq_mul_sq
    (Finset.univ : Finset (Fin n)) (fun _ => (1 : ℝ)) (fun i => a i + 2)
  have hb : (∑ i : Fin n, (a i + (2 : ℝ))) ^ 2 ≤
      (n : ℝ) * ∑ i : Fin n, (a i + (2 : ℝ)) ^ 2 := by
    simpa only [one_mul, one_pow, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one] using hs
  simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hb (by norm_num : (0 : ℝ) ≤ 11)

#print axioms target_lemma

end CrowdSharp.Lemmas
