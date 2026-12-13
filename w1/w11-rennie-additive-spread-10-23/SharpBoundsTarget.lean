import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under w1/w11-rennie-additive-spread-10-23/ (exclude .lake/) -/


open scoped Classical

namespace SharpBounds

/-- Locked CrowdSharp Wave 11 Constant Specification (`w11-rennie-additive-spread-10-23` — Matrix Analysis · Rennie Additive Conditioning):
    Rennie Additive Reverse Cauchy–Schwarz Constant on Spectral Interval [10, 23].
    B. C. Rennie's (1963) exact additive spectral bound E[X] + pq·E[1/X] ≤ p + q = 33 on [10, 23], strictly sharpening the decoupled endpoint sum p + pq/q = 46. -/
def target_pred (C : ℝ) : Prop :=
  0 < C ∧ ∀ (n : ℕ) (w x : Fin n → ℝ),
    (∀ i : Fin n, 0 ≤ w i ∧ (10 : ℝ) ≤ x i ∧ x i ≤ (23 : ℝ)) →
    (∑ i : Fin n, w i) = 1 →
    (∑ i : Fin n, w i * x i) + (230 : ℝ) * (∑ i : Fin n, w i / x i) ≤ C

theorem target_bound : target_pred (33) := by
  refine ⟨by norm_num, ?_⟩
  intro n w x h hw
  have hpoint (i : Fin n) : w i * x i + (230 : ℝ) * (w i / x i) ≤ (33 : ℝ) * w i := by
    obtain ⟨hwi, hlo, hhi⟩ := h i
    have hxpos : 0 < x i := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 10) hlo
    have hgap := mul_nonneg (sub_nonneg.mpr hlo) (sub_nonneg.mpr hhi)
    have hfrac : (230 : ℝ) / x i ≤ 33 - x i := by
      apply (div_le_iff₀ hxpos).2
      nlinarith only [hgap]
    calc
      w i * x i + (230 : ℝ) * (w i / x i) = w i * (x i + 230 / x i) := by
        simp only [div_eq_mul_inv]
        ring
      _ ≤ w i * 33 := mul_le_mul_of_nonneg_left (by linarith only [hfrac]) hwi
      _ = 33 * w i := mul_comm _ _
  calc
    (∑ i, w i * x i) + (230 : ℝ) * (∑ i, w i / x i) =
        ∑ i, (w i * x i + (230 : ℝ) * (w i / x i)) := by
          rw [Finset.sum_add_distrib, Finset.mul_sum]
    _ ≤ ∑ i, (33 : ℝ) * w i := Finset.sum_le_sum fun i _ => hpoint i
    _ = 33 := by rw [← Finset.mul_sum, hw, mul_one]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
