/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under w1/w11-rennie-additive-spread-10-21/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/- @donor: additive-reverse-cauchy-on-interval | Weighted mean plus scaled reciprocal mean on a positive interval.
-/
private theorem reverse_cauchy {n : ℕ} (w x : Fin n → ℝ) (lo hi : ℝ)
    (hlo : 0 < lo)
    (hx : ∀ i, 0 ≤ w i ∧ lo ≤ x i ∧ x i ≤ hi)
    (hw : (∑ i, w i) = 1) :
    (∑ i, w i * x i) + lo*hi * (∑ i, w i / x i) ≤ lo+hi := by
  have point (i : Fin n) : w i*x i + lo*hi * (w i/x i) ≤ (lo+hi)*w i := by
    obtain ⟨hwi, hli, hhi⟩ := hx i
    have hxi := hlo.trans_le hli
    have h : (lo*hi)/x i ≤ lo+hi-x i := (div_le_iff₀ hxi).2 (by
      have hp := mul_nonneg (sub_nonneg.mpr hli) (sub_nonneg.mpr hhi)
      nlinarith only [hp])
    calc
      _ = w i * (x i+(lo*hi)/x i) := by ring
      _ ≤ w i * (lo+hi) := mul_le_mul_of_nonneg_left (by linarith only [h]) hwi
      _ = _ := mul_comm _ _
  calc
    _ = ∑ i, (w i*x i + lo*hi*(w i/x i)) := by
      rw [Finset.sum_add_distrib, Finset.mul_sum]
    _ ≤ ∑ i, (lo+hi)*w i := Finset.sum_le_sum fun i _ => point i
    _ = _ := by rw [← Finset.mul_sum, hw, mul_one]

example {n : ℕ} (w x : Fin n → ℝ) (hx : ∀ i, 0 ≤ w i ∧ 2 ≤ x i ∧ x i ≤ 5)
    (hw : (∑ i, w i) = 1) :
    (∑ i, w i*x i) + 10 * (∑ i, w i/x i) ≤ 7 := by
  have h := reverse_cauchy w x 2 5 (by norm_num) hx hw
  norm_num at h
  exact h
/- @end_donor -/


open scoped Classical

namespace SharpBounds

/-- Locked CrowdSharp Wave 11 Constant Specification (`w11-rennie-additive-spread-10-21` — Matrix Analysis · Rennie Additive Conditioning):
    Rennie Additive Reverse Cauchy–Schwarz Constant on Spectral Interval [10, 21].
    B. C. Rennie's (1963) exact additive spectral bound E[X] + pq·E[1/X] ≤ p + q = 31 on [10, 21], strictly sharpening the decoupled endpoint sum p + pq/q = 42. -/
def target_pred (C : ℝ) : Prop :=
  0 < C ∧ ∀ (n : ℕ) (w x : Fin n → ℝ),
    (∀ i : Fin n, 0 ≤ w i ∧ (10 : ℝ) ≤ x i ∧ x i ≤ (21 : ℝ)) →
    (∑ i : Fin n, w i) = 1 →
    (∑ i : Fin n, w i * x i) + (210 : ℝ) * (∑ i : Fin n, w i / x i) ≤ C

theorem target_bound : target_pred (31) := by
  refine ⟨by norm_num, ?_⟩
  intro n w x hx hw
  have h := reverse_cauchy w x (10) 21 (by norm_num) hx hw
  norm_num at h ⊢
  exact h

end SharpBounds

#print axioms SharpBounds.target_bound
