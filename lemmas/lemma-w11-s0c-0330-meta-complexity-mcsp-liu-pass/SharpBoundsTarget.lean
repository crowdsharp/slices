/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.w11_s0c_0330_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : w11_s0c_0330_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w11-s0c-0330-meta-complexity-mcsp-liu-pass`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w11-s0c-0330-meta-complexity-mcsp-liu-pass/ (exclude .lake/) -/

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w11-s0c-0330-meta-complexity-mcsp-liu-pass`) feeding `summit-meta-complexity-mcsp-liu-pass` (Meta-Complexity, MCSP, Liu–Pass (OWF ⇔ K^t) & Hirahara Reductions Summit):
    Two-Bin Sedrakyan Information-Pooling Convexity Lemma (Weights (30, 9)) -/
def w11_s0c_0330_spec : Prop :=
  ∀ (n : ℕ) (a₁ a₂ b₁ b₂ : Fin n → ℝ),
    (∀ i : Fin n, 0 < b₁ i ∧ 0 < b₂ i) →
    (∑ i : Fin n, ((30 : ℝ) * (a₁ i + a₂ i)) ^ 2 / ((9 : ℝ) * (b₁ i + b₂ i))) ≤
      (∑ i : Fin n, (((30 : ℝ) * a₁ i) ^ 2 / ((9 : ℝ) * b₁ i) + ((30 : ℝ) * a₂ i) ^ 2 / ((9 : ℝ) * b₂ i)))

theorem target_lemma : w11_s0c_0330_spec := by
  intro n a₁ a₂ b₁ b₂ h
  apply Finset.sum_le_sum
  intro i _
  let x := (30 : ℝ) * a₁ i
  let y := (30 : ℝ) * a₂ i
  let u := (9 : ℝ) * b₁ i
  let v := (9 : ℝ) * b₂ i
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

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
