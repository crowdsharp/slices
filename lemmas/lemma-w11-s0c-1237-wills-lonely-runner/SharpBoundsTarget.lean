/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.w11_s0c_1237_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : w11_s0c_1237_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w11-s0c-1237-wills-lonely-runner`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w11-s0c-1237-wills-lonely-runner/ (exclude .lake/) -/

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Basic.Real.Basic

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w11-s0c-1237-wills-lonely-runner`) feeding `summit-wills-lonely-runner` (Wills–Cusick Lonely Runner Conjecture (Gap ≥ 1/(k + 1))):
    Bipartite Incidence Row-Square vs. Total-Weight Cauchy Bound (Row Scale 34, Offset 30) -/
def w11_s0c_1237_spec : Prop :=
  ∀ (r c : ℕ) (M : Fin r → Fin c → ℝ),
    (∑ i : Fin r, ∑ j : Fin c, ((34 : ℝ) * M i j + (30 : ℝ))) ^ 2 ≤
      (r : ℝ) * (c : ℝ) * (∑ i : Fin r, ∑ j : Fin c, ((34 : ℝ) * M i j + (30 : ℝ)) ^ 2)

theorem target_lemma : w11_s0c_1237_spec := by
  intro r c M
  simpa [Fintype.sum_prod_type, Fintype.card_prod, Nat.cast_mul, mul_assoc] using
    (sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin r × Fin c)))
      (f := fun ij => (34:ℝ) * M ij.1 ij.2 + 30))
end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
