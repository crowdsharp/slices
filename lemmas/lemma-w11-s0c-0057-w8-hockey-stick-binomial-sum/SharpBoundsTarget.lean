/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.w11_s0c_0057_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : w11_s0c_0057_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w11-s0c-0057-w8-hockey-stick-binomial-sum`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w11-s0c-0057-w8-hockey-stick-binomial-sum/ (exclude .lake/) -/

import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w11-s0c-0057-w8-hockey-stick-binomial-sum`) feeding `summit-w8-hockey-stick-binomial-sum` (Hockey-Stick Binomial Summation Identity (∑_{i=r}^n C(i, r) = C(n + 1, r + 1))):
    Bipartite Incidence Row-Square vs. Total-Weight Cauchy Bound (Row Scale 15, Offset 3) -/
def w11_s0c_0057_spec : Prop :=
  ∀ (r c : ℕ) (M : Fin r → Fin c → ℝ),
    (∑ i : Fin r, ∑ j : Fin c, ((15 : ℝ) * M i j + (3 : ℝ))) ^ 2 ≤
      (r : ℝ) * (c : ℝ) * (∑ i : Fin r, ∑ j : Fin c, ((15 : ℝ) * M i j + (3 : ℝ)) ^ 2)

theorem target_lemma : w11_s0c_0057_spec := by
  intro r c M
  have hx := Finset.sum_mul_sq_le_sq_mul_sq
    (Finset.univ : Finset (Fin r × Fin c)) (fun _ => (1 : ℝ))
    (fun p => (15 : ℝ) * M p.1 p.2 + 3)
  simpa only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_prod,
    Fintype.card_fin, Nat.cast_mul, nsmul_eq_mul, mul_one, Fintype.sum_prod_type] using hx

#print axioms target_lemma

end CrowdSharp.Lemmas
