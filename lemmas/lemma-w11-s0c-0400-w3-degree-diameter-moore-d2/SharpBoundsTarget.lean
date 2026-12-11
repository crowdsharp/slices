/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.w11_s0c_0400_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : w11_s0c_0400_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w11-s0c-0400-w3-degree-diameter-moore-d2`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w11-s0c-0400-w3-degree-diameter-moore-d2/ (exclude .lake/) -/

import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.NormNum

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w11-s0c-0400-w3-degree-diameter-moore-d2`) feeding `summit-w3-degree-diameter-moore-d2` (Degree-Diameter Problem (Diameter 2 & 3 Moore Bounds) Summit):
    Bipartite Incidence Row-Square vs. Total-Weight Cauchy Bound (Row Scale 14, Offset 11) -/
def w11_s0c_0400_spec : Prop :=
  ∀ (r c : ℕ) (M : Fin r → Fin c → ℝ),
    (∑ i : Fin r, ∑ j : Fin c, ((14 : ℝ) * M i j + (11 : ℝ))) ^ 2 ≤
      (r : ℝ) * (c : ℝ) * (∑ i : Fin r, ∑ j : Fin c, ((14 : ℝ) * M i j + (11 : ℝ)) ^ 2)

theorem target_lemma : w11_s0c_0400_spec := by
  intro r c M
  have hb := Finset.sum_mul_sq_le_sq_mul_sq
    (Finset.univ : Finset (Fin r × Fin c)) (fun _ => (1 : ℝ))
    (fun p => (14 : ℝ) * M p.1 p.2 + 11)
  simpa only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_prod,
    Fintype.card_fin, Nat.cast_mul, nsmul_eq_mul, mul_one, Fintype.sum_prod_type] using hb

#print axioms target_lemma

end CrowdSharp.Lemmas
