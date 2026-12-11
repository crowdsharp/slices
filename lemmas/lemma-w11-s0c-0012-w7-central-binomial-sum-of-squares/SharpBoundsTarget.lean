/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.w11_s0c_0012_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : w11_s0c_0012_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w11-s0c-0012-w7-central-binomial-sum-of-squares`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w11-s0c-0012-w7-central-binomial-sum-of-squares/ (exclude .lake/) -/

import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.NormNum

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w11-s0c-0012-w7-central-binomial-sum-of-squares`) feeding `summit-w7-central-binomial-sum-of-squares` (Sum of Squared Binomial Coefficients (∑_{k=0}^n C(n, k)² = C(2n, n))):
    Bipartite Incidence Row-Square vs. Total-Weight Cauchy Bound (Row Scale 13, Offset 2) -/
def w11_s0c_0012_spec : Prop :=
  ∀ (r c : ℕ) (M : Fin r → Fin c → ℝ),
    (∑ i : Fin r, ∑ j : Fin c, ((13 : ℝ) * M i j + (2 : ℝ))) ^ 2 ≤
      (r : ℝ) * (c : ℝ) * (∑ i : Fin r, ∑ j : Fin c, ((13 : ℝ) * M i j + (2 : ℝ)) ^ 2)

theorem target_lemma : w11_s0c_0012_spec := by
  intro r c M
  have hb := Finset.sum_mul_sq_le_sq_mul_sq
    (Finset.univ : Finset (Fin r × Fin c)) (fun _ => (1 : ℝ))
    (fun p => (13 : ℝ) * M p.1 p.2 + 2)
  simpa only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_prod,
    Fintype.card_fin, Nat.cast_mul, nsmul_eq_mul, mul_one, Fintype.sum_prod_type] using hb

#print axioms target_lemma

end CrowdSharp.Lemmas
