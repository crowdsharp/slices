/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.w9_s0_1212_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : w9_s0_1212_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w9-s0-1212-w8-pascal-alternating-binomial-sum`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w9-s0-1212-w8-pascal-alternating-binomial-sum/ (exclude .lake/) -/

import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w9-s0-1212-w8-pascal-alternating-binomial-sum`) feeding `summit-w8-pascal-alternating-binomial-sum` (Pascal's Alternating Binomial Sum Identity (∑_{k=0}^n (−1)^k C(n, k) = 0 for n ≥ 1)):
    Weighted Degree-Square Cauchy–Turán Deficit Lemma (Part Count r = 29, Multiplier m = 15) -/
def w9_s0_1212_spec : Prop :=
  ∀ (n : ℕ) (d : Fin n → ℝ),
    (∑ i : Fin n, ((29 : ℝ) * d i + (15 : ℝ))) ^ 2 ≤
      (n : ℝ) * (∑ i : Fin n, ((29 : ℝ) * d i + (15 : ℝ)) ^ 2)

theorem target_lemma : w9_s0_1212_spec := by
  intro n d
  have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n))
    (fun _ => (1 : ℝ)) (fun i => (29 : ℝ) * d i + 15)
  simpa only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one] using h

#print axioms target_lemma

end CrowdSharp.Lemmas
