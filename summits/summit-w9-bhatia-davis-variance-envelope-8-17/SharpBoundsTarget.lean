/- CrowdSharp Grand Problem Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    SharpBounds.target_conjecture : Prop (DO NOT MODIFY)
   Required Export:  theorem target_theorem : target_conjecture := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/summits/submit (JSON `summit_id`: `summit-w9-bhatia-davis-variance-envelope-8-17`, single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under summits/summit-w9-bhatia-davis-variance-envelope-8-17/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/- @donor: bounded-range-second-moment | Sharp second moment bound and interval variance cap.
-/
private theorem moment_le {n : ℕ} (w x : Fin n → ℝ) (lo hi : ℝ)
    (hx : ∀ i, 0 ≤ w i ∧ lo ≤ x i ∧ x i ≤ hi)
    (hw : (∑ i, w i) = 1) :
    (∑ i, w i * (x i)^2) ≤ (lo+hi) * (∑ i, w i*x i) - lo*hi := by
  have point (i : Fin n) :
      w i * (x i)^2 ≤ (lo+hi) * (w i*x i) - (lo*hi)*w i := by
    obtain ⟨hwi, hlo, hhi⟩ := hx i
    have h := mul_nonneg hwi (mul_nonneg (sub_nonneg.mpr hlo) (sub_nonneg.mpr hhi))
    nlinarith only [h]
  calc
    _ ≤ ∑ i, ((lo+hi) * (w i*x i) - (lo*hi)*w i) :=
      Finset.sum_le_sum fun i _ => point i
    _ = _ := by
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hw, mul_one]

private theorem interval_variance_le {n : ℕ} (w x : Fin n → ℝ) (lo hi : ℝ)
    (hx : ∀ i, 0 ≤ w i ∧ lo ≤ x i ∧ x i ≤ hi)
    (hw : (∑ i, w i) = 1) :
    (∑ i, w i * (x i)^2) - (∑ i, w i*x i)^2 ≤ (hi-lo)^2/4 := by
  have hh := moment_le w x lo hi hx hw
  have hs := sq_nonneg ((2 : ℝ) * (∑ i, w i*x i) - (lo+hi))
  nlinarith only [hh, hs]

example {n : ℕ} (w x : Fin n → ℝ) (hx : ∀ i, 0 ≤ w i ∧ 4 ≤ x i ∧ x i ≤ 7)
    (hw : (∑ i, w i) = 1) :
    (∑ i, w i * (x i)^2) - (∑ i, w i*x i)^2 ≤ 9/4 := by
  have h := interval_variance_le w x 4 7 hx hw
  norm_num at h ⊢
  exact h
/- @end_donor -/


open scoped Classical

namespace SharpBounds

/-- Classical ∀n Capstone Summit (`summit-w9-bhatia-davis-variance-envelope-8-17`, `S-1808`):
    Bhatia–Davis All-n Exact Mean-Zero Variance Envelope on Asymmetric Support [−8, 17].
    Proves the exact Bhatia–Davis (2000) asymmetric variance bound ∑ w_i x_i² ≤ a·b = 136 for all finite discrete probability distributions supported in [−8, 17] with zero mean.
    Submit via `POST /api/summits/submit` or PR to `https://github.com/crowdsharp/slices` under `summits/summit-w9-bhatia-davis-variance-envelope-8-17/`. -/
def target_conjecture : Prop :=
  ∀ (n : ℕ) (w x : Fin n → ℝ),
    (∀ i : Fin n, 0 ≤ w i ∧ (-(8 : ℝ)) ≤ x i ∧ x i ≤ (17 : ℝ)) →
    (∑ i : Fin n, w i) = 1 →
    (∑ i : Fin n, w i * x i) = 0 →
    (∑ i : Fin n, w i * (x i) ^ 2) ≤ (136 : ℝ)

theorem target_theorem : target_conjecture := by
  intro n w x hx hw hm
  have h := moment_le w x (-8) 17 hx hw
  rw [hm] at h
  norm_num at h ⊢
  exact h

end SharpBounds

#print axioms SharpBounds.target_theorem
