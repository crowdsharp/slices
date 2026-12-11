/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.w10_s0b_0332_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : w10_s0b_0332_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w10-s0b-0332-w9-farey-sequence-order`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w10-s0b-0332-w9-farey-sequence-order/ (exclude .lake/) -/

import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.NormNum

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w10-s0b-0332-w9-farey-sequence-order`) feeding `summit-w9-farey-sequence-order` (Farey Sequence Length |F_N| = 1 + ∑_{k≤N} φ(k) Summit):
    Weighted Mean-Square vs. Linear Sieve Sum Cauchy Deficit Lemma (Scale κ = 5, Shift m = 10) -/
def w10_s0b_0332_spec : Prop :=
  ∀ (n : ℕ) (a : Fin n → ℝ),
    (5 : ℝ) * (∑ i : Fin n, (a i + (10 : ℝ))) ^ 2 ≤
      (5 : ℝ) * (n : ℝ) * (∑ i : Fin n, (a i + (10 : ℝ)) ^ 2)

theorem target_lemma : w10_s0b_0332_spec := by
  intro n a
  have hb := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n))
    (fun _ => (1 : ℝ)) (fun i => a i + 10)
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one] at hb
  simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hb (by norm_num : (0 : ℝ) ≤ 5)

#print axioms target_lemma

end CrowdSharp.Lemmas
