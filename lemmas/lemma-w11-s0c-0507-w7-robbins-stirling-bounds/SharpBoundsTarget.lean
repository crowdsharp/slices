import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith.Frontend
import Mathlib.Tactic.NormNum.Ineq
import Mathlib.Tactic.NormNum.Inv
import Mathlib.Tactic.Ring.RingNF
import Mathlib.Tactic.FieldSimp

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.w11_s0c_0507_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : w11_s0c_0507_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w11-s0c-0507-w7-robbins-stirling-bounds`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w11-s0c-0507-w7-robbins-stirling-bounds/ (exclude .lake/) -/



open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w11-s0c-0507-w7-robbins-stirling-bounds`) feeding `summit-w7-robbins-stirling-bounds` (Robbins–Stirling Factorial Tightness e^{1/(12n+1)} Checkpoints Summit):
    Two-Bin Sedrakyan Information-Pooling Convexity Lemma (Weights (35, 13)) -/
def w11_s0c_0507_spec : Prop :=
  ∀ (n : ℕ) (a₁ a₂ b₁ b₂ : Fin n → ℝ),
    (∀ i : Fin n, 0 < b₁ i ∧ 0 < b₂ i) →
    (∑ i : Fin n, ((35 : ℝ) * (a₁ i + a₂ i)) ^ 2 / ((13 : ℝ) * (b₁ i + b₂ i))) ≤
      (∑ i : Fin n, (((35 : ℝ) * a₁ i) ^ 2 / ((13 : ℝ) * b₁ i) + ((35 : ℝ) * a₂ i) ^ 2 / ((13 : ℝ) * b₂ i)))

theorem target_lemma : w11_s0c_0507_spec := by
  intro n a b c d hc
  apply Finset.sum_le_sum
  intro i hi
  let x := a i
  let y := b i
  let p := c i
  let q := d i
  have hp : 0 < p := (hc i).1
  have hq : 0 < q := (hc i).2
  have hpq : 0 < p+q := add_pos hp hq
  have he : ((35*x)^2/(13*p)+(35*y)^2/(13*q))-((35*(x+y))^2/(13*(p+q))) =
      (35*(x*q-y*p))^2/(13*p*q*(p+q)) := by
    field_simp [hp.ne',hq.ne',hpq.ne']
    ring
  apply sub_nonneg.mp
  change 0 ≤ ((35*x)^2/(13*p)+(35*y)^2/(13*q))-((35*(x+y))^2/(13*(p+q)))
  rw [he]
  exact div_nonneg (sq_nonneg _) (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hp.le) hq.le) hpq.le)

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
