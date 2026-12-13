import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Fin
import Mathlib.Algebra.Order.Archimedean.Real.Basic

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.w11_s0c_0373_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : w11_s0c_0373_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w11-s0c-0373-w2-singleton-hamming-codes`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w11-s0c-0373-w2-singleton-hamming-codes/ (exclude .lake/) -/



open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w11-s0c-0373-w2-singleton-hamming-codes`) feeding `summit-w2-singleton-hamming-codes` (Singleton, Hamming Sphere-Packing & Plotkin Error-Correcting Codes Summit):
    Bipartite Incidence Row-Square vs. Total-Weight Cauchy Bound (Row Scale 30, Offset 10) -/
def w11_s0c_0373_spec : Prop :=
  ∀ (r c : ℕ) (M : Fin r → Fin c → ℝ),
    (∑ i : Fin r, ∑ j : Fin c, ((30 : ℝ) * M i j + (10 : ℝ))) ^ 2 ≤
      (r : ℝ) * (c : ℝ) * (∑ i : Fin r, ∑ j : Fin c, ((30 : ℝ) * M i j + (10 : ℝ)) ^ 2)

theorem target_lemma : w11_s0c_0373_spec := by
  intro r c M
  let f : Fin r × Fin c → ℝ := fun p => 30 * M p.1 p.2 + 10
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Fin r × Fin c => (1 : ℝ)) f
  simpa only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one,
    Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Nat.cast_mul,
    ← Finset.univ_product_univ, Finset.card_product, Nat.cast_mul, Finset.sum_product, f] using h

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
