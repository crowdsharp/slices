import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/- @donor: shifted-reciprocal-finite-tail | Exact finite tail identity for 1/(m(m+r)) and its endpoint windows. -/
noncomputable def reciprocal_window (r m : ℕ) : ℝ :=
  ∑ j ∈ Finset.range r, 1 / (((m+j : ℕ) : ℝ))

private theorem reciprocal_window_diff (r m : ℕ) :
    reciprocal_window r m - reciprocal_window r (m+1) =
      1 / (m : ℝ) - 1 / (((m+r : ℕ) : ℝ)) := by
  induction r with
  | zero => simp [reciprocal_window]
  | succ r ih =>
    have hstep (x : ℕ) :
        reciprocal_window (r+1) x = reciprocal_window r x + 1 / (((x+r : ℕ) : ℝ)) := by
      simp only [reciprocal_window, Finset.sum_range_succ]
    rw [hstep m, hstep (m+1)]
    calc
      _ = (reciprocal_window r m - reciprocal_window r (m+1)) +
          (1 / (((m+r : ℕ) : ℝ)) - 1 / (((m+1+r : ℕ) : ℝ))) := by ring
      _ = _ := by rw [ih, show m+1+r = m+(r+1) by omega]; ring

private theorem shifted_reciprocal_partial_fraction (r m : ℕ) (hr : 0 < r) (hm : 0 < m) :
    (1 : ℝ) / ((m : ℝ) * ((m : ℝ) + r)) =
      (1 / (m : ℝ) - 1 / (((m+r : ℕ) : ℝ))) / (r : ℝ) := by
  have hm' : 0 < (m : ℝ) := by exact_mod_cast hm
  have hr' : 0 < (r : ℝ) := by exact_mod_cast hr
  rw [Nat.cast_add]
  field_simp [hm'.ne', hr'.ne', (add_pos hm' hr').ne'] <;> ring

theorem shifted_reciprocal_tail_identity (r N k : ℕ) (hr : 0 < r) :
    (∑ m ∈ Finset.Icc (N+1) (N+k), (1 : ℝ) / ((m : ℝ)*((m : ℝ)+r))) =
      (reciprocal_window r (N+1) - reciprocal_window r (N+k+1)) / (r : ℝ) := by
  induction k with
  | zero =>
    have hI : Finset.Icc (N+1) (N+0) = ∅ := Finset.Icc_eq_empty (by omega)
    simp [hI]
  | succ k ih =>
    change (∑ m ∈ Finset.Icc (N+1) (N+k+1), (1 : ℝ) / ((m : ℝ)*((m : ℝ)+r))) =
      (reciprocal_window r (N+1) - reciprocal_window r (N+k+1+1)) / (r : ℝ)
    rw [Finset.sum_Icc_succ_top (by omega : N+1 ≤ N+k+1), ih,
      shifted_reciprocal_partial_fraction r (N+k+1) hr (by omega), ← reciprocal_window_diff r (N+k+1)]
    ring

private theorem reciprocal_window_le (r m : ℕ) (hm : 0 < m) :
    reciprocal_window r m ≤ (r : ℝ)*(1 / (m : ℝ)) := by
  have hm' : 0 < (m : ℝ) := by exact_mod_cast hm
  unfold reciprocal_window
  calc
    _ ≤ ∑ j ∈ Finset.range r, (1 / (m : ℝ)) := by
      apply Finset.sum_le_sum
      intro j _
      exact one_div_le_one_div_of_le hm' (by exact_mod_cast Nat.le_add_right m j)
    _ = _ := by simp [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

example : (∑ m ∈ Finset.Icc (2 : ℕ) 2, (1 : ℝ) / ((m : ℝ)*((m : ℝ)+1))) =
    (reciprocal_window 1 2 - reciprocal_window 1 3) / (1 : ℝ) :=
  shifted_reciprocal_tail_identity 1 1 1 (by norm_num)
/- @end_donor -/

open scoped Classical

namespace SharpBounds

/-- Locked CrowdSharp Wave 9 Constant Specification (`w9-telescoping-rational-tail-step-4-cutoff-33` — Analytic Number Theory · Explicit Remainder Tails):
    All-Horizon Shifted Reciprocal Tail Constant ∑_{m>33} 1/(m(m+4)) (Step r = 4).
    Exact supremum over all M ∈ ℕ of ∑_{m=34}^M 1/(m(m+4)): partial-fraction telescoping yields (1/4)∑_{j=1}^4 1/(33+j) = 89389/3170160, strictly sharpening the integral majorant 1/33. -/
def target_pred (C : ℝ) : Prop :=
  0 < C ∧ ∀ M : ℕ,
    (∑ m ∈ Finset.Icc (34) M, (1 : ℝ) / (((m : ℝ)) * ((m : ℝ) + (4 : ℝ)))) ≤ C

end SharpBounds

namespace SharpBounds
private theorem tail_exact_initial_window : reciprocal_window 4 34 / (4 : ℝ) = (89389/3170160 : ℝ) := by
  norm_num [reciprocal_window, Finset.sum_range_succ]

private theorem tail_exact_finite (k : ℕ) :
    (∑ m ∈ Finset.Icc (34 : ℕ) (33+k), (1 : ℝ) / ((m : ℝ)*((m : ℝ)+(4 : ℝ)))) =
      (reciprocal_window 4 34 - reciprocal_window 4 (33+k+1)) / (4 : ℝ) := by
  simpa only [Nat.reduceAdd, Nat.cast_one, Nat.cast_ofNat] using
    shifted_reciprocal_tail_identity 4 33 k (by norm_num)

theorem target_bound : target_pred (89389/3170160 : ℝ) := by
  refine ⟨by norm_num, ?_⟩
  intro M
  by_cases hM : M < 33
  · rw [Finset.Icc_eq_empty (by omega : ¬ 34 ≤ M)]
    norm_num
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt hM)
    rw [tail_exact_finite k, sub_div, tail_exact_initial_window]
    apply sub_le_self
    unfold reciprocal_window
    positivity

theorem lower_bound_for_any_valid_constant (C : ℝ) (hc : target_pred C) : (89389/3170160 : ℝ) ≤ C := by
  by_contra! hn
  obtain ⟨k,hk⟩ := exists_nat_gt ((1:ℝ) / ((89389/3170160 : ℝ) - C))
  have hp : 0 < (((33+k+1 : ℕ) : ℝ)) := by exact_mod_cast (by omega : 0 < 33+k+1)
  have hk' : (k : ℝ) ≤ (((33+k+1 : ℕ) : ℝ)) := by exact_mod_cast (by omega : k ≤ 33+k+1)
  have hsmall : (1 : ℝ) / (((33+k+1 : ℕ) : ℝ)) < (89389/3170160 : ℝ) - C := by
    apply (div_lt_iff₀ hp).2
    have hlt := (div_lt_iff₀ (sub_pos.mpr hn)).mp (hk.trans_le hk')
    simpa only [mul_comm] using hlt
  have hwnd : reciprocal_window 4 (33+k+1) / (4 : ℝ) ≤ 1 / (((33+k+1 : ℕ) : ℝ)) := by
    apply (div_le_iff₀ (by norm_num : 0 < (4 : ℝ))).2
    have h := reciprocal_window_le 4 (33+k+1) (by omega)
    norm_num only [Nat.cast_one, Nat.cast_ofNat] at h
    simpa only [mul_comm] using h
  have htail := hc.2 (33+k)
  rw [tail_exact_finite k, sub_div, tail_exact_initial_window] at htail
  linarith only [htail, hwnd, hsmall]

end SharpBounds

#print axioms SharpBounds.target_bound
#print axioms SharpBounds.lower_bound_for_any_valid_constant
