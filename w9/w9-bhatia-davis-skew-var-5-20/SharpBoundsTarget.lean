/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under w9/w9-bhatia-davis-skew-var-5-20/ (exclude .lake/) -/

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

/-- Locked CrowdSharp Wave 9 Constant Specification (`w9-bhatia-davis-skew-var-5-20` — Probability & Concentration · Bhatia–Davis Variance):
    Bhatia–Davis Exact Mean-Zero Variance Proxy on Asymmetric Interval [−5, 20].
    Bhatia–Davis (2000) exact second-moment bound for mean-zero random variables supported in [−5, 20]: sharp constant a·b = 100 vs. symmetric L∞ envelope b² = 400. -/
def target_pred (C : ℝ) : Prop :=
  0 < C ∧ ∀ (n : ℕ) (w x : Fin n → ℝ),
    (∀ i : Fin n, 0 ≤ w i ∧ (-(5 : ℝ)) ≤ x i ∧ x i ≤ (20 : ℝ)) →
    (∑ i : Fin n, w i) = 1 →
    (∑ i : Fin n, w i * x i) = 0 →
    (∑ i : Fin n, w i * (x i) ^ 2) ≤ C

theorem target_bound : target_pred (100) := by
  refine ⟨by norm_num, ?_⟩
  intro n w x hx hw hm
  have h := moment_le w x (-5) 20 hx hw
  rw [hm] at h
  norm_num at h ⊢
  exact h

end SharpBounds

#print axioms SharpBounds.target_bound
