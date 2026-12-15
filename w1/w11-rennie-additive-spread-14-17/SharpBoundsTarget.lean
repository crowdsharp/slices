import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under w1/w11-rennie-additive-spread-14-17/ (exclude .lake/) -/


open scoped Classical

namespace SharpBounds

/-- Locked CrowdSharp Wave 11 Constant Specification (`w11-rennie-additive-spread-14-17` — Matrix Analysis · Rennie Additive Conditioning):
    Rennie Additive Reverse Cauchy–Schwarz Constant on Spectral Interval [14, 17].
    B. C. Rennie's (1963) exact additive spectral bound E[X] + pq·E[1/X] ≤ p + q = 31 on [14, 17], strictly sharpening the decoupled endpoint sum p + pq/q = 34. -/
def target_pred (C : ℝ) : Prop :=
  0 < C ∧ ∀ (n : ℕ) (w x : Fin n → ℝ),
    (∀ i : Fin n, 0 ≤ w i ∧ (14 : ℝ) ≤ x i ∧ x i ≤ (17 : ℝ)) →
    (∑ i : Fin n, w i) = 1 →
    (∑ i : Fin n, w i * x i) + (238 : ℝ) * (∑ i : Fin n, w i / x i) ≤ C

theorem target_bound : target_pred (31) := by
  refine ⟨by norm_num, ?_⟩
  intro n w x h hmass
  let A : ℝ := ∑ i : Fin n, w i * x i
  let B : ℝ := ∑ i : Fin n, w i / x i
  have hpos (i : Fin n) : 0 < x i := lt_of_lt_of_le (by norm_num) (h i).2.1
  have hpt (i : Fin n) : w i*x i + (238 : ℝ)*(w i/x i) ≤ (31 : ℝ)*w i := by
    obtain ⟨hwi, hlo, hhi⟩ := h i
    have hsec : x i + (238 : ℝ)/x i ≤ (31 : ℝ) := by
      apply (mul_le_mul_iff_of_pos_right (hpos i)).mp
      rw [add_mul, div_mul_cancel₀ _ (hpos i).ne']
      nlinarith only [mul_nonneg (sub_nonneg.mpr hlo) (sub_nonneg.mpr hhi)]
    calc
      _ = w i*(x i + (238 : ℝ)/x i) := by ring
      _ ≤ w i*(31 : ℝ) := mul_le_mul_of_nonneg_left hsec hwi
      _ = _ := mul_comm _ _
  have hsum : A + (238 : ℝ)*B ≤ (31 : ℝ)*(∑ i : Fin n, w i) := by
    simpa only [A, B, Finset.sum_add_distrib, ← Finset.mul_sum] using
      (Finset.sum_le_sum (s := (Finset.univ : Finset (Fin n))) (fun i _ => hpt i))

  rw [hmass, mul_one] at hsum
  exact hsum

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
