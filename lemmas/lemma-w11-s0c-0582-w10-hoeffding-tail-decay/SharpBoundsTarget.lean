import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith.Frontend
import Mathlib.Tactic.NormNum.Ineq
import Mathlib.Tactic.FieldSimp

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.w11_s0c_0582_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : w11_s0c_0582_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w11-s0c-0582-w10-hoeffding-tail-decay`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w11-s0c-0582-w10-hoeffding-tail-decay/ (exclude .lake/) -/



open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w11-s0c-0582-w10-hoeffding-tail-decay`) feeding `summit-w10-hoeffding-tail-decay` (Hoeffding Two-Sided Tail Ceiling 2 exp(-2nε²) Summit):
    Two-Bin Sedrakyan Information-Pooling Convexity Lemma (Weights (24, 15)) -/
def w11_s0c_0582_spec : Prop :=
  ∀ (n : ℕ) (a₁ a₂ b₁ b₂ : Fin n → ℝ),
    (∀ i : Fin n, 0 < b₁ i ∧ 0 < b₂ i) →
    (∑ i : Fin n, ((24 : ℝ) * (a₁ i + a₂ i)) ^ 2 / ((15 : ℝ) * (b₁ i + b₂ i))) ≤
      (∑ i : Fin n, (((24 : ℝ) * a₁ i) ^ 2 / ((15 : ℝ) * b₁ i) + ((24 : ℝ) * a₂ i) ^ 2 / ((15 : ℝ) * b₂ i)))

theorem target_lemma : w11_s0c_0582_spec := by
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
  have he : ((24*x)^2/(15*p)+(24*y)^2/(15*q))-((24*(x+y))^2/(15*(p+q))) =
      (24*(x*q-y*p))^2/(15*p*q*(p+q)) := by
    field_simp [hp.ne',hq.ne',hpq.ne']
    ring
  apply sub_nonneg.mp
  change 0 ≤ ((24*x)^2/(15*p)+(24*y)^2/(15*q))-((24*(x+y))^2/(15*(p+q)))
  rw [he]
  exact div_nonneg (sq_nonneg _) (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hp.le) hq.le) hpq.le)

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
