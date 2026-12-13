import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Fin
import Mathlib.Basic.Real.Basic

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.w11_new_049_3_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : w11_new_049_3_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w11-new-049-3-prophet-inequality-bounded-cap-h`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w11-new-049-3-prophet-inequality-bounded-cap-h/ (exclude .lake/) -/



open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w11-new-049-3-prophet-inequality-bounded-cap-h`) feeding `summit-w11-prophet-inequality-bounded-cap-h10` (Bounded-Payoff Prophet Stopping Competitive Theorem at Payoff Cap H = 10):
    Bipartite Incidence Row-Square vs. Total-Weight Cauchy Bound (Row Scale 28, Offset 13) -/
def w11_new_049_3_spec : Prop :=
  ∀ (r c : ℕ) (M : Fin r → Fin c → ℝ),
    (∑ i : Fin r, ∑ j : Fin c, ((28 : ℝ) * M i j + (13 : ℝ))) ^ 2 ≤
      (r : ℝ) * (c : ℝ) * (∑ i : Fin r, ∑ j : Fin c, ((28 : ℝ) * M i j + (13 : ℝ)) ^ 2)

theorem target_lemma : w11_new_049_3_spec := by
  intro rows cols M
  let v (ij : Fin rows × Fin cols) := (28 : ℝ) * M ij.1 ij.2 + 13
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ => (1 : ℝ)) v
  simpa only [one_mul, one_pow, Finset.sum_const, Finset.card_univ,
    Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_mul,
    Fintype.sum_prod_type, v] using h

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
