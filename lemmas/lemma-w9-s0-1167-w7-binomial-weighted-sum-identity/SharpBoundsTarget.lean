/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.w9_s0_1167_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : w9_s0_1167_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w9-s0-1167-w7-binomial-weighted-sum-identity`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w9-s0-1167-w7-binomial-weighted-sum-identity/ (exclude .lake/) -/

import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w9-s0-1167-w7-binomial-weighted-sum-identity`) feeding `summit-w7-binomial-weighted-sum-identity` (Weighted Binomial Sum Identity (∑_{k=0}^n k C(n, k) = n · 2^{n−1})):
    Weighted Degree-Square Cauchy–Turán Deficit Lemma (Part Count r = 21, Multiplier m = 14) -/
def w9_s0_1167_spec : Prop :=
  ∀ (n : ℕ) (d : Fin n → ℝ),
    (∑ i : Fin n, ((21 : ℝ) * d i + (14 : ℝ))) ^ 2 ≤
      (n : ℝ) * (∑ i : Fin n, ((21 : ℝ) * d i + (14 : ℝ)) ^ 2)

theorem target_lemma : w9_s0_1167_spec := by
  intro n d
  have hb := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n))
    (fun _ => (1 : ℝ)) (fun i => (21 : ℝ) * d i + 14)
  simpa only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one] using hb

#print axioms target_lemma

end CrowdSharp.Lemmas
