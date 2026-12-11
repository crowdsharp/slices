/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.w11_s0c_0025_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : w11_s0c_0025_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w11-s0c-0025-w7-catalan-segner-convolution`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w11-s0c-0025-w7-catalan-segner-convolution/ (exclude .lake/) -/

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Prod
import Mathlib.Basic.Real.Basic

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w11-s0c-0025-w7-catalan-segner-convolution`) feeding `summit-w7-catalan-segner-convolution` (Catalan Growth Recurrence ((n + 2) C_{n+1} = 2 (2n + 1) C_n for All n ∈ ℕ)):
    Bipartite Incidence Row-Square vs. Total-Weight Cauchy Bound (Row Scale 26, Offset 2) -/
def w11_s0c_0025_spec : Prop :=
  ∀ (r c : ℕ) (M : Fin r → Fin c → ℝ),
    (∑ i : Fin r, ∑ j : Fin c, ((26 : ℝ) * M i j + (2 : ℝ))) ^ 2 ≤
      (r : ℝ) * (c : ℝ) * (∑ i : Fin r, ∑ j : Fin c, ((26 : ℝ) * M i j + (2 : ℝ)) ^ 2)

theorem target_lemma : w11_s0c_0025_spec := by
  intro r c M
  have h := Finset.sum_mul_sq_le_sq_mul_sq (R := ℝ)
    (Finset.univ : Finset (Fin r × Fin c)) (fun _ => 1)
    (fun p => (26 : ℝ) * M p.1 p.2 + 2)
  rw [← Finset.univ_product_univ, Finset.sum_product, Finset.sum_product,
    Finset.sum_product] at h
  simpa [Fintype.card_fin, Nat.cast_mul, mul_assoc] using h

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
