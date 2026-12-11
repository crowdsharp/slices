/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.w11_new_109_1_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : w11_new_109_1_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w11-new-109-1-free-order-prophet-secretary-ran`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w11-new-109-1-free-order-prophet-secretary-ran/ (exclude .lake/) -/

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Prod
import Mathlib.Basic.Real.Basic

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w11-new-109-1-free-order-prophet-secretary-ran`) feeding `summit-w11-free-order-prophet-secretary-random-arrival-frontier` (Free-Order & Random-Order Prophet Inequality Sharp Constant (~0.7451) Frontier):
    Bipartite Incidence Row-Square vs. Total-Weight Cauchy Bound (Row Scale 34, Offset 17) -/
def w11_new_109_1_spec : Prop :=
  ∀ (r c : ℕ) (M : Fin r → Fin c → ℝ),
    (∑ i : Fin r, ∑ j : Fin c, ((34 : ℝ) * M i j + (17 : ℝ))) ^ 2 ≤
      (r : ℝ) * (c : ℝ) * (∑ i : Fin r, ∑ j : Fin c, ((34 : ℝ) * M i j + (17 : ℝ)) ^ 2)

theorem target_lemma : w11_new_109_1_spec := by
  intro r c M
  have h := Finset.sum_mul_sq_le_sq_mul_sq (R := ℝ)
    (Finset.univ : Finset (Fin r × Fin c)) (fun _ => 1)
    (fun p => (34 : ℝ) * M p.1 p.2 + 17)
  rw [← Finset.univ_product_univ, Finset.sum_product, Finset.sum_product,
    Finset.sum_product] at h
  simpa [Fintype.card_fin, Nat.cast_mul, mul_assoc] using h

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
