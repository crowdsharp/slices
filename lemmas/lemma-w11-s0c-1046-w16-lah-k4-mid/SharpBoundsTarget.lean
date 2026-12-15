import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Fin
import Mathlib.Basic.Real.Basic

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.w11_s0c_1046_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : w11_s0c_1046_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w11-s0c-1046-w16-lah-k4-mid`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w11-s0c-1046-w16-lah-k4-mid/ (exclude .lake/) -/



open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w11-s0c-1046-w16-lah-k4-mid`) feeding `summit-w16-lah-k4-mid` (Lah L(n, 4) Mid-Scale Envelope Summit):
    Bipartite Incidence Row-Square vs. Total-Weight Cauchy Bound (Row Scale 15, Offset 26) -/
def w11_s0c_1046_spec : Prop :=
  ∀ (r c : ℕ) (M : Fin r → Fin c → ℝ),
    (∑ i : Fin r, ∑ j : Fin c, ((15 : ℝ) * M i j + (26 : ℝ))) ^ 2 ≤
      (r : ℝ) * (c : ℝ) * (∑ i : Fin r, ∑ j : Fin c, ((15 : ℝ) * M i j + (26 : ℝ)) ^ 2)

theorem target_lemma : w11_s0c_1046_spec := by
  intro rows cols M
  let v (ij : Fin rows × Fin cols) := (15 : ℝ) * M ij.1 ij.2 + 26
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ => (1 : ℝ)) v
  simpa only [one_mul, one_pow, Finset.sum_const, Finset.card_univ,
    Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_mul,
    Fintype.sum_prod_type, v] using h

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
