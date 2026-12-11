import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Fin
import Mathlib.Basic.Real.Basic

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.w11_s0c_0417_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : w11_s0c_0417_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w11-s0c-0417-w4-harmonic-numbers-exact`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w11-s0c-0417-w4-harmonic-numbers-exact/ (exclude .lake/) -/



open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w11-s0c-0417-w4-harmonic-numbers-exact`) feeding `summit-w4-harmonic-numbers-exact` (Exact Harmonic Numbers H_n = ∑_{k=1}^n 1/k & Euler γ Summit):
    Bipartite Incidence Row-Square vs. Total-Weight Cauchy Bound (Row Scale 31, Offset 11) -/
def w11_s0c_0417_spec : Prop :=
  ∀ (r c : ℕ) (M : Fin r → Fin c → ℝ),
    (∑ i : Fin r, ∑ j : Fin c, ((31 : ℝ) * M i j + (11 : ℝ))) ^ 2 ≤
      (r : ℝ) * (c : ℝ) * (∑ i : Fin r, ∑ j : Fin c, ((31 : ℝ) * M i j + (11 : ℝ)) ^ 2)

theorem target_lemma : w11_s0c_0417_spec := by
  intro r c M
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Fin r × Fin c => (1 : ℝ))
    (fun ij => 31 * M ij.1 ij.2 + 11)
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_prod,
    Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_mul, Fintype.sum_prod_type] at h
  exact h

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
