/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.w11_s0c_0011_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : w11_s0c_0011_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w11-s0c-0011-w7-binomial-weighted-sum-identity`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w11-s0c-0011-w7-binomial-weighted-sum-identity/ (exclude .lake/) -/

import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.NormNum

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w11-s0c-0011-w7-binomial-weighted-sum-identity`) feeding `summit-w7-binomial-weighted-sum-identity` (Weighted Binomial Sum Identity (∑_{k=0}^n k C(n, k) = n · 2^{n−1})):
    Bipartite Incidence Row-Square vs. Total-Weight Cauchy Bound (Row Scale 12, Offset 2) -/
def w11_s0c_0011_spec : Prop :=
  ∀ (r c : ℕ) (M : Fin r → Fin c → ℝ),
    (∑ i : Fin r, ∑ j : Fin c, ((12 : ℝ) * M i j + (2 : ℝ))) ^ 2 ≤
      (r : ℝ) * (c : ℝ) * (∑ i : Fin r, ∑ j : Fin c, ((12 : ℝ) * M i j + (2 : ℝ)) ^ 2)

theorem target_lemma : w11_s0c_0011_spec := by
  intro r c M
  have hb := Finset.sum_mul_sq_le_sq_mul_sq
    (Finset.univ : Finset (Fin r × Fin c)) (fun _ => (1 : ℝ))
    (fun p => (12 : ℝ) * M p.1 p.2 + 2)
  simpa only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_prod,
    Fintype.card_fin, Nat.cast_mul, nsmul_eq_mul, mul_one, Fintype.sum_prod_type] using hb

#print axioms target_lemma

end CrowdSharp.Lemmas
