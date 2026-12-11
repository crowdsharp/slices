/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.w11_new_126_3_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : w11_new_126_3_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w11-new-126-3-auction-revenue-single-sample-pr`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w11-new-126-3-auction-revenue-single-sample-pr/ (exclude .lake/) -/

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w11-new-126-3-auction-revenue-single-sample-pr`) feeding `summit-w11-auction-revenue-single-sample-prophet-dhangwatnotai-frontier` (Single-Sample Prior-Independent Optimal Auction Approximation Ratio Frontier):
    Two-Bin Sedrakyan Information-Pooling Convexity Lemma (Weights (44, 18)) -/
def w11_new_126_3_spec : Prop :=
  ∀ (n : ℕ) (a₁ a₂ b₁ b₂ : Fin n → ℝ),
    (∀ i : Fin n, 0 < b₁ i ∧ 0 < b₂ i) →
    (∑ i : Fin n, ((44 : ℝ) * (a₁ i + a₂ i)) ^ 2 / ((18 : ℝ) * (b₁ i + b₂ i))) ≤
      (∑ i : Fin n, (((44 : ℝ) * a₁ i) ^ 2 / ((18 : ℝ) * b₁ i) + ((44 : ℝ) * a₂ i) ^ 2 / ((18 : ℝ) * b₂ i)))

theorem target_lemma : w11_new_126_3_spec := by
  intro n a₁ a₂ b₁ b₂ h
  apply Finset.sum_le_sum
  intro i _
  let x := (44 : ℝ) * a₁ i
  let y := (44 : ℝ) * a₂ i
  let u := (18 : ℝ) * b₁ i
  let v := (18 : ℝ) * b₂ i
  have hu : 0 < u := mul_pos (by norm_num) (h i).1
  have hv : 0 < v := mul_pos (by norm_num) (h i).2
  have huv := add_pos hu hv
  have hid : x^2/u + y^2/v - (x+y)^2/(u+v) = (x*v-y*u)^2/(u*v*(u+v)) := by
    field_simp [hu.ne', hv.ne', huv.ne']
    ring
  have hle : (x+y)^2/(u+v) ≤ x^2/u + y^2/v := by
    rw [← sub_nonneg, hid]
    positivity
  simpa only [x, y, u, v, ← mul_add] using hle

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
