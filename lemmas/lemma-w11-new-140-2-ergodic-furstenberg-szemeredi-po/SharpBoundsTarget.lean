/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.w11_new_140_2_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : w11_new_140_2_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w11-new-140-2-ergodic-furstenberg-szemeredi-po`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w11-new-140-2-ergodic-furstenberg-szemeredi-po/ (exclude .lake/) -/

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Prod
import Mathlib.Basic.Real.Basic

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w11-new-140-2-ergodic-furstenberg-szemeredi-po`) feeding `summit-w11-ergodic-furstenberg-szemeredi-polynomial-progression-frontier` (Quantitative Peluse–Prendiville Polynomial Progression Density Bounds Frontier):
    Bipartite Incidence Row-Square vs. Total-Weight Cauchy Bound (Row Scale 42, Offset 19) -/
def w11_new_140_2_spec : Prop :=
  ∀ (r c : ℕ) (M : Fin r → Fin c → ℝ),
    (∑ i : Fin r, ∑ j : Fin c, ((42 : ℝ) * M i j + (19 : ℝ))) ^ 2 ≤
      (r : ℝ) * (c : ℝ) * (∑ i : Fin r, ∑ j : Fin c, ((42 : ℝ) * M i j + (19 : ℝ)) ^ 2)

theorem target_lemma : w11_new_140_2_spec := by
  intro r c M
  have h := Finset.sum_mul_sq_le_sq_mul_sq (R := ℝ)
    (Finset.univ : Finset (Fin r × Fin c)) (fun _ => 1)
    (fun p => (42 : ℝ) * M p.1 p.2 + 19)
  rw [← Finset.univ_product_univ, Finset.sum_product, Finset.sum_product,
    Finset.sum_product] at h
  simpa [Fintype.card_fin, Nat.cast_mul, mul_assoc] using h

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
