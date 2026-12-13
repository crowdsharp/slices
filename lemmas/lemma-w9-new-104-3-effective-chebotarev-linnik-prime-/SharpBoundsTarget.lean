import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.w9_new_104_3_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : w9_new_104_3_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w9-new-104-3-effective-chebotarev-linnik-prime-`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w9-new-104-3-effective-chebotarev-linnik-prime- (exclude .lake/) -/



open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w9-new-104-3-effective-chebotarev-linnik-prime-`) feeding `summit-w9-effective-chebotarev-linnik-prime-power-frontier` (Explicit Effective Chebotarev Density & Prime-Power Modulus Linnik Constant Frontier):
    Selberg Weighted Sieve Quadratic-Form Cauchy Lower Bound (Scale Parameter κ = 22, Offset m = 7) -/
def w9_new_104_3_spec : Prop :=
  ∀ (n : ℕ) (w lam : Fin n → ℝ),
    (∀ i : Fin n, 0 ≤ w i) →
    (∑ i : Fin n, lam i) ^ 2 ≤
      (∑ i : Fin n, (lam i) ^ 2 / ((22 : ℝ) * w i + (7 : ℝ))) * (∑ i : Fin n, ((22 : ℝ) * w i + (7 : ℝ)))

theorem target_lemma : w9_new_104_3_spec := by
  intro n w lam hw
  let weight (i : Fin n) : ℝ := 22 * w i + 7
  have hpos (i : Fin n) : 0 < weight i :=
    add_pos_of_nonneg_of_pos (mul_nonneg (Nat.cast_nonneg 22) (hw i))
      (Nat.cast_pos.mpr (by decide : 0 < (7 : ℕ)))
  refine Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul Finset.univ
    (fun i _ => div_nonneg (sq_nonneg _) (hpos i).le) (fun i _ => (hpos i).le) ?_
  exact fun i _ => (div_mul_cancel₀ _ (hpos i).ne').ge

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
