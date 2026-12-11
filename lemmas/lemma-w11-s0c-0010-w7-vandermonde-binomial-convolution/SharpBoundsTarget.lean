/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.w11_s0c_0010_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : w11_s0c_0010_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w11-s0c-0010-w7-vandermonde-binomial-convolution`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w11-s0c-0010-w7-vandermonde-binomial-convolution/ (exclude .lake/) -/

import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w11-s0c-0010-w7-vandermonde-binomial-convolution`) feeding `summit-w7-vandermonde-binomial-convolution` (Vandermonde's Binomial Convolution Identity (∑_{k=0}^r C(m, k) C(n, r − k) = C(m + n, r))):
    Bipartite Incidence Row-Square vs. Total-Weight Cauchy Bound (Row Scale 11, Offset 2) -/
def w11_s0c_0010_spec : Prop :=
  ∀ (r c : ℕ) (M : Fin r → Fin c → ℝ),
    (∑ i : Fin r, ∑ j : Fin c, ((11 : ℝ) * M i j + (2 : ℝ))) ^ 2 ≤
      (r : ℝ) * (c : ℝ) * (∑ i : Fin r, ∑ j : Fin c, ((11 : ℝ) * M i j + (2 : ℝ)) ^ 2)

theorem target_lemma : w11_s0c_0010_spec := by
  intro r c M
  have h := Finset.sum_mul_sq_le_sq_mul_sq
    (Finset.univ : Finset (Fin r × Fin c)) (fun _ => (1 : ℝ))
    (fun p => (11 : ℝ) * M p.1 p.2 + 2)
  simpa only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_prod,
    Fintype.card_fin, Nat.cast_mul, nsmul_eq_mul, mul_one, Fintype.sum_prod_type] using h

#print axioms target_lemma

end CrowdSharp.Lemmas
