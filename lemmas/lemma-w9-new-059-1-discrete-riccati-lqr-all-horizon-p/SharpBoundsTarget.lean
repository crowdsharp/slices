import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.w9_new_059_1_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : w9_new_059_1_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w9-new-059-1-discrete-riccati-lqr-all-horizon-p`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w9-new-059-1-discrete-riccati-lqr-all-horizon-p/ (exclude .lake/) -/



open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w9-new-059-1-discrete-riccati-lqr-all-horizon-p`) feeding `summit-w9-discrete-riccati-lqr-all-horizon-p-10` (Discrete Algebraic Riccati All-Horizon LQR Bellmann Lower Bound Theorem (Riccati Fixed Point P* = 10)):
    Selberg Weighted Sieve Quadratic-Form Cauchy Lower Bound (Scale Parameter κ = 33, Offset m = 3) -/
def w9_new_059_1_spec : Prop :=
  ∀ (n : ℕ) (w lam : Fin n → ℝ),
    (∀ i : Fin n, 0 ≤ w i) →
    (∑ i : Fin n, lam i) ^ 2 ≤
      (∑ i : Fin n, (lam i) ^ 2 / ((33 : ℝ) * w i + (3 : ℝ))) * (∑ i : Fin n, ((33 : ℝ) * w i + (3 : ℝ)))

theorem target_lemma : w9_new_059_1_spec := by
  intro n w lam hw
  let weight (i : Fin n) : ℝ := 33 * w i + 3
  have hpos (i : Fin n) : 0 < weight i :=
    add_pos_of_nonneg_of_pos (mul_nonneg (Nat.cast_nonneg 33) (hw i))
      (Nat.cast_pos.mpr (by decide : 0 < (3 : ℕ)))
  refine Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul Finset.univ
    (fun i _ => div_nonneg (sq_nonneg _) (hpos i).le) (fun i _ => (hpos i).le) ?_
  exact fun i _ => (div_mul_cancel₀ _ (hpos i).ne').ge

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
