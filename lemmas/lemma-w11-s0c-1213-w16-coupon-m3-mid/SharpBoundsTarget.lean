import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.w11_s0c_1213_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : w11_s0c_1213_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w11-s0c-1213-w16-coupon-m3-mid`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w11-s0c-1213-w16-coupon-m3-mid/ (exclude .lake/) -/



open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w11-s0c-1213-w16-coupon-m3-mid`) feeding `summit-w16-coupon-m3-mid` (Coupon Moment n² H_n^(3) Mid-Scale Envelope Summit):
    Two-Bin Sedrakyan Information-Pooling Convexity Lemma (Weights (10, 30)) -/
def w11_s0c_1213_spec : Prop :=
  ∀ (n : ℕ) (a₁ a₂ b₁ b₂ : Fin n → ℝ),
    (∀ i : Fin n, 0 < b₁ i ∧ 0 < b₂ i) →
    (∑ i : Fin n, ((10 : ℝ) * (a₁ i + a₂ i)) ^ 2 / ((30 : ℝ) * (b₁ i + b₂ i))) ≤
      (∑ i : Fin n, (((10 : ℝ) * a₁ i) ^ 2 / ((30 : ℝ) * b₁ i) + ((10 : ℝ) * a₂ i) ^ 2 / ((30 : ℝ) * b₂ i)))

private theorem weighted_two_bin (x y b d : ℝ) (hb : 0 < b) (hd : 0 < d) :
    (10 * (x + y)) ^ 2 / (30 * (b + d)) ≤
      (10 * x) ^ 2 / (30 * b) + (10 * y) ^ 2 / (30 * d) := by
  rw [← sub_nonneg]
  have hs : 0 < b + d := add_pos hb hd
  have h :
      (10 * x) ^ 2 / (30 * b) + (10 * y) ^ 2 / (30 * d) -
          (10 * (x + y)) ^ 2 / (30 * (b + d)) =
        (10 * (d * x - b * y)) ^ 2 / (30 * b * d * (b + d)) := by
    field_simp [hb.ne', hd.ne', hs.ne']
    ring
  rw [h]
  exact div_nonneg (sq_nonneg _) (mul_nonneg
    (mul_nonneg (mul_nonneg (by norm_num) hb.le) hd.le) hs.le)

theorem target_lemma : w11_s0c_1213_spec := by
  intro n a₁ a₂ b₁ b₂ h
  refine Finset.sum_le_sum fun i _ => ?_
  obtain ⟨h₁, h₂⟩ := h i
  exact weighted_two_bin (a₁ i) (a₂ i) (b₁ i) (b₂ i) h₁ h₂

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
