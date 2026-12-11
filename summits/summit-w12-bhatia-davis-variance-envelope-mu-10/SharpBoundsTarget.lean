/- CrowdSharp Grand Problem Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    SharpBounds.target_conjecture : Prop (DO NOT MODIFY)
   Required Export:  theorem target_theorem : target_conjecture := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/summits/submit (JSON `summit_id`: `summit-w12-bhatia-davis-variance-envelope-mu-10`, single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under summits/summit-w12-bhatia-davis-variance-envelope-mu-10/ (exclude .lake/) -/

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

/-- Classical ∀n Capstone Summit (`summit-w12-bhatia-davis-variance-envelope-mu-10`, `S-2200`):
    Bhatia–Davis All-n Mean-Constrained Variance Upper Bound on [0, 21] at Mean μ = 10.
    Proves Bhatia & Davis's (2000) sharp variance upper bound Var(X) ≤ (M − μ)(μ − m) = 110 across all finite probability distributions on [0, 21] with mean 10.
    Submit via `POST /api/summits/submit` or PR to `https://github.com/crowdsharp/slices` under `summits/summit-w12-bhatia-davis-variance-envelope-mu-10/`. -/
def target_conjecture : Prop :=
  ∀ (n : ℕ) (w x : Fin n → ℝ),
    (∀ i : Fin n, 0 ≤ w i ∧ 0 ≤ x i ∧ x i ≤ (21 : ℝ)) →
    (∑ i : Fin n, w i) = 1 →
    (∑ i : Fin n, w i * x i) = (10 : ℝ) →
    (∑ i : Fin n, w i * (x i - (10 : ℝ)) ^ 2) ≤ (110 : ℝ)

theorem target_theorem : target_conjecture := by
  intro n w x hx hw hm
  have h := variance_le w x 10 21 hx hw hm
  norm_num at h ⊢
  exact h

end SharpBounds

#print axioms SharpBounds.target_theorem
