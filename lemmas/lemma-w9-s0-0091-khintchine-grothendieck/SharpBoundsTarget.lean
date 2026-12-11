import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring.RingNF
import Mathlib.Tactic.Linarith.Frontend
import Mathlib.Tactic.NormNum.Ineq
import Mathlib.Tactic.NormNum.Inv

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.w9_s0_0091_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : w9_s0_0091_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w9-s0-0091-khintchine-grothendieck`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w9-s0-0091-khintchine-grothendieck/ (exclude .lake/) -/



open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w9-s0-0091-khintchine-grothendieck`) feeding `summit-khintchine-grothendieck` (Khintchine Moments, Hypercontractivity & Grothendieck Constant):
    Discrete Second-Moment Paley–Zygmund & Centered Variance Identity (Shift μ_0 = 18/4) -/
def w9_s0_0091_spec : Prop :=
  ∀ (n : ℕ) (w x : Fin n → ℝ),
    (∀ i : Fin n, 0 ≤ w i) →
    (∑ i : Fin n, w i) = 1 →
    (∑ i : Fin n, w i * (x i - (∑ j : Fin n, w j * x j)) ^ 2) ≤
      (∑ i : Fin n, w i * (x i - ((18 : ℝ) / (4 : ℝ))) ^ 2)

theorem target_lemma : w9_s0_0091_spec := by
  intro n w x h0 hw
  let θ := (18:ℝ)/4
  let m := ∑ i : Fin n, w i * x i
  change (∑ i, w i * (x i - m)^2) ≤ ∑ i, w i * (x i - θ)^2
  have center : (∑ i : Fin n, w i * (x i - m)) = 0 := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hw, one_mul, m, sub_self]
  have variance : (∑ i : Fin n, w i * (x i - θ)^2) =
      (∑ i : Fin n, w i * (x i - m)^2) + (m - θ)^2 := calc
    _ = ∑ i : Fin n, (w i * (x i - m)^2 +
        w i * (x i - m) * (2 * (m - θ)) + w i * (m - θ)^2) := by
          apply Finset.sum_congr rfl
          intro i _
          ring
    _ = _ := by
      simp only [Finset.sum_add_distrib, ← Finset.sum_mul, center,
        zero_mul, add_zero, hw, one_mul]
  rw [variance]
  exact le_add_of_nonneg_right (sq_nonneg _)

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
