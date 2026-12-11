import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring.RingNF
import Mathlib.Tactic.NormNum.Ineq

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.w9_s0_1230_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : w9_s0_1230_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w9-s0-1230-explicit-shiu-brun-titchmarsh`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w9-s0-1230-explicit-shiu-brun-titchmarsh/ (exclude .lake/) -/



open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w9-s0-1230-explicit-shiu-brun-titchmarsh`) feeding `summit-explicit-shiu-brun-titchmarsh` (Explicit Shiu Multiplicative Brun–Titchmarsh & Hensel–Lehman Filtered Sieve):
    Selberg Weighted Sieve Quadratic-Form Cauchy Lower Bound (Scale Parameter κ = 10, Offset m = 16) -/
def w9_s0_1230_spec : Prop :=
  ∀ (n : ℕ) (w lam : Fin n → ℝ),
    (∀ i : Fin n, 0 ≤ w i) →
    (∑ i : Fin n, lam i) ^ 2 ≤
      (∑ i : Fin n, (lam i) ^ 2 / ((10 : ℝ) * w i + (16 : ℝ))) * (∑ i : Fin n, ((10 : ℝ) * w i + (16 : ℝ)))

theorem target_lemma : w9_s0_1230_spec := by
  intro n w l hw
  have hp (i : Fin n) : 0 < 10*w i + 16 := by
    exact add_pos_of_nonneg_of_pos (mul_nonneg (by norm_num) (hw i)) (by norm_num)
  apply Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul
  · intro i hi
    exact div_nonneg (sq_nonneg _) (hp i).le
  · exact fun i _ => (hp i).le
  · intro i hi
    rw [div_mul_cancel₀ _ (hp i).ne']

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
