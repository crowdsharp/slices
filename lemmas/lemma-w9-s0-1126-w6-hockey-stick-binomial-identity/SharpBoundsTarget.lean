/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.w9_s0_1126_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : w9_s0_1126_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w9-s0-1126-w6-hockey-stick-binomial-identity`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w9-s0-1126-w6-hockey-stick-binomial-identity/ (exclude .lake/) -/

import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w9-s0-1126-w6-hockey-stick-binomial-identity`) feeding `summit-w6-hockey-stick-binomial-identity` (Hockey-Stick Binomial Identity (∑_{k=r}^n C(k, r) = C(n + 1, r + 1) for All n, r ∈ ℕ)):
    Weighted Degree-Square Cauchy–Turán Deficit Lemma (Part Count r = 17, Multiplier m = 13) -/
def w9_s0_1126_spec : Prop :=
  ∀ (n : ℕ) (d : Fin n → ℝ),
    (∑ i : Fin n, ((17 : ℝ) * d i + (13 : ℝ))) ^ 2 ≤
      (n : ℝ) * (∑ i : Fin n, ((17 : ℝ) * d i + (13 : ℝ)) ^ 2)

theorem target_lemma : w9_s0_1126_spec := by
  intro n d
  have hb := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n))
    (fun _ => (1 : ℝ)) (fun i => (17 : ℝ) * d i + 13)
  simpa only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one] using hb

#print axioms target_lemma

end CrowdSharp.Lemmas
