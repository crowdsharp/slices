/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under w1/w12-bhatia-davis-variance-cap-21-mean-13/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/- @donor: bounded-range-finite-variance | Sharp Bhatia–Davis upper bound at a prescribed mean.
-/
private theorem variance_le {n : ℕ} (w x : Fin n → ℝ) (m hi : ℝ)
    (hx : ∀ i, 0 ≤ w i ∧ 0 ≤ x i ∧ x i ≤ hi)
    (hw : (∑ i, w i) = 1) (hm : (∑ i, w i * x i) = m) :
    (∑ i, w i * (x i - m)^2) ≤ (hi - m) * m := by
  have point (i : Fin n) :
      w i * (x i - m)^2 ≤ (hi - 2*m) * (w i * x i) + m^2 * w i := by
    obtain ⟨hwi, hxi, hhi⟩ := hx i
    have h := mul_nonneg hwi (mul_nonneg hxi (sub_nonneg.mpr hhi))
    nlinarith only [h]
  calc
    (∑ i, w i * (x i - m)^2) ≤
        ∑ i, ((hi - 2*m) * (w i * x i) + m^2 * w i) :=
      Finset.sum_le_sum fun i _ => point i
    _ = (hi - m) * m := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hw, hm]
      ring

example {n : ℕ} (w x : Fin n → ℝ)
    (hx : ∀ i, 0 ≤ w i ∧ 0 ≤ x i ∧ x i ≤ 4)
    (hw : (∑ i, w i) = 1) (hm : (∑ i, w i * x i) = 1) :
    (∑ i, w i * (x i - 1)^2) ≤ 3 := by
  have h := variance_le w x 1 4 hx hw hm
  norm_num at h ⊢
  exact h
/- @end_donor -/


open scoped Classical

namespace SharpBounds

/-- Locked CrowdSharp Wave 12 (50k Milestone) Constant Specification (`w12-bhatia-davis-variance-cap-21-mean-13` — Probability · Moment & Concentration Inequalities):
    Bhatia–Davis Mean-Constrained Variance Upper Bound on [0, 21] at Expectation μ = 13.
    R. Bhatia and C. Davis's (2000) exact mean-pinned variance ceiling (M − μ)(μ − 0) = 104 on [0, 21] at mean μ = 13, strictly improving Popoviciu's (1935) bound M²/4 = 441/4. -/
def target_pred (C : ℝ) : Prop :=
  0 < C ∧ ∀ (n : ℕ) (w x : Fin n → ℝ),
    (∀ i : Fin n, 0 ≤ w i ∧ 0 ≤ x i ∧ x i ≤ (21 : ℝ)) →
    (∑ i : Fin n, w i) = 1 →
    (∑ i : Fin n, w i * x i) = (13 : ℝ) →
    (∑ i : Fin n, w i * (x i - (13 : ℝ)) ^ 2) ≤ C

theorem target_bound : target_pred (104) := by
  refine ⟨by norm_num, ?_⟩
  intro n w x hx hw hm
  have h := variance_le w x 13 21 hx hw hm
  norm_num at h ⊢
  exact h

end SharpBounds

#print axioms SharpBounds.target_bound
