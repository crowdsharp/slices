import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Fin
import Mathlib.Basic.Real.Basic

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.w11_s0c_0275_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : w11_s0c_0275_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w11-s0c-0275-matroid-submodularity-spanning-trees`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w11-s0c-0275-matroid-submodularity-spanning-trees/ (exclude .lake/) -/



open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w11-s0c-0275-matroid-submodularity-spanning-trees`) feeding `summit-matroid-submodularity-spanning-trees` (Matroid Theory, Submodularity & Kirchhoff Spanning Trees Summit):
    Bipartite Incidence Row-Square vs. Total-Weight Cauchy Bound (Row Scale 18, Offset 8) -/
def w11_s0c_0275_spec : Prop :=
  ∀ (r c : ℕ) (M : Fin r → Fin c → ℝ),
    (∑ i : Fin r, ∑ j : Fin c, ((18 : ℝ) * M i j + (8 : ℝ))) ^ 2 ≤
      (r : ℝ) * (c : ℝ) * (∑ i : Fin r, ∑ j : Fin c, ((18 : ℝ) * M i j + (8 : ℝ)) ^ 2)

theorem target_lemma : w11_s0c_0275_spec := by
  intro r c M
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Fin r × Fin c => (1 : ℝ))
    (fun ij => 18 * M ij.1 ij.2 + 8)
  simpa only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_prod,
    Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_mul, Fintype.sum_prod_type] using h

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
