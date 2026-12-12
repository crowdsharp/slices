import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.w11_s0c_0456_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : w11_s0c_0456_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w11-s0c-0456-w5-coupon-collector-expected`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w11-s0c-0456-w5-coupon-collector-expected/ (exclude .lake/) -/



open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w11-s0c-0456-w5-coupon-collector-expected`) feeding `summit-w5-coupon-collector-expected` (Coupon Collector Expected Draws n·H_n Exact Rational Bounds Summit):
    Two-Bin Sedrakyan Information-Pooling Convexity Lemma (Weights (27, 12)) -/
def w11_s0c_0456_spec : Prop :=
  ∀ (n : ℕ) (a₁ a₂ b₁ b₂ : Fin n → ℝ),
    (∀ i : Fin n, 0 < b₁ i ∧ 0 < b₂ i) →
    (∑ i : Fin n, ((27 : ℝ) * (a₁ i + a₂ i)) ^ 2 / ((12 : ℝ) * (b₁ i + b₂ i))) ≤
      (∑ i : Fin n, (((27 : ℝ) * a₁ i) ^ 2 / ((12 : ℝ) * b₁ i) + ((27 : ℝ) * a₂ i) ^ 2 / ((12 : ℝ) * b₂ i)))

private theorem weighted_two_bin (x y b d : ℝ) (hb : 0 < b) (hd : 0 < d) :
    (27 * (x + y)) ^ 2 / (12 * (b + d)) ≤
      (27 * x) ^ 2 / (12 * b) + (27 * y) ^ 2 / (12 * d) := by
  rw [← sub_nonneg]
  have hs : 0 < b + d := add_pos hb hd
  have h :
      (27 * x) ^ 2 / (12 * b) + (27 * y) ^ 2 / (12 * d) -
          (27 * (x + y)) ^ 2 / (12 * (b + d)) =
        (27 * (d * x - b * y)) ^ 2 / (12 * b * d * (b + d)) := by
    field_simp [hb.ne', hd.ne', hs.ne']
    ring
  rw [h]
  exact div_nonneg (sq_nonneg _) (mul_nonneg
    (mul_nonneg (mul_nonneg (by norm_num) hb.le) hd.le) hs.le)

theorem target_lemma : w11_s0c_0456_spec := by
  intro n a₁ a₂ b₁ b₂ h
  refine Finset.sum_le_sum fun i _ => ?_
  obtain ⟨h₁, h₂⟩ := h i
  exact weighted_two_bin (a₁ i) (a₂ i) (b₁ i) (b₂ i) h₁ h₂

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
