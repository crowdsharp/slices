import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring.RingNF
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Fintype.Prod

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.w11_s0c_0300_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : w11_s0c_0300_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w11-s0c-0300-young-tableaux-rsk-asm-tilings`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w11-s0c-0300-young-tableaux-rsk-asm-tilings/ (exclude .lake/) -/



open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w11-s0c-0300-young-tableaux-rsk-asm-tilings`) feeding `summit-young-tableaux-rsk-asm-tilings` (Hook-Length Young Tableaux, RSK, Alternating Sign Matrices & Tilings Summit):
    Bipartite Incidence Row-Square vs. Total-Weight Cauchy Bound (Row Scale 43, Offset 8) -/
def w11_s0c_0300_spec : Prop :=
  ∀ (r c : ℕ) (M : Fin r → Fin c → ℝ),
    (∑ i : Fin r, ∑ j : Fin c, ((43 : ℝ) * M i j + (8 : ℝ))) ^ 2 ≤
      (r : ℝ) * (c : ℝ) * (∑ i : Fin r, ∑ j : Fin c, ((43 : ℝ) * M i j + (8 : ℝ)) ^ 2)

theorem target_lemma : w11_s0c_0300_spec := by
  intro r c M
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun _ : Fin r × Fin c => (1 : ℝ)) (fun z => (43 : ℝ) * M z.1 z.2 + 8)
  simpa only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_prod,
      Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_mul, Fintype.sum_prod_type] using h

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
