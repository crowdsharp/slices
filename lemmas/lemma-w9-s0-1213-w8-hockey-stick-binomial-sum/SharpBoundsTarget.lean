/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.w9_s0_1213_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : w9_s0_1213_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w9-s0-1213-w8-hockey-stick-binomial-sum`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w9-s0-1213-w8-hockey-stick-binomial-sum/ (exclude .lake/) -/

import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w9-s0-1213-w8-hockey-stick-binomial-sum`) feeding `summit-w8-hockey-stick-binomial-sum` (Hockey-Stick Binomial Summation Identity (∑_{i=r}^n C(i, r) = C(n + 1, r + 1))):
    Weighted Degree-Square Cauchy–Turán Deficit Lemma (Part Count r = 30, Multiplier m = 15) -/
def w9_s0_1213_spec : Prop :=
  ∀ (n : ℕ) (d : Fin n → ℝ),
    (∑ i : Fin n, ((30 : ℝ) * d i + (15 : ℝ))) ^ 2 ≤
      (n : ℝ) * (∑ i : Fin n, ((30 : ℝ) * d i + (15 : ℝ)) ^ 2)

theorem target_lemma : w9_s0_1213_spec := by
  intro n d
  have hd := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n))
    (fun _ => (1 : ℝ)) (fun i => (30 : ℝ) * d i + 15)
  simpa only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one] using hd

#print axioms target_lemma

end CrowdSharp.Lemmas
