import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Positivity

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
  rw [Nat.cast_add, div_sub_div _ _ hm'.ne' (add_pos hm' hr').ne']
  simp only [one_mul, mul_one, add_sub_cancel_left]
  rw [div_right_comm, div_self hr'.ne']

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
    rw [← add_div, sub_add_sub_cancel]

private theorem reciprocal_window_le (r m : ℕ) (hm : 0 < m) :
    reciprocal_window r m ≤ (r : ℝ)*(1 / (m : ℝ)) := by
  have hm' : 0 < (m : ℝ) := by exact_mod_cast hm
  unfold reciprocal_window
  calc
    _ ≤ ∑ j ∈ Finset.range r, (1 / (m : ℝ)) := by
      exact Finset.sum_le_sum fun j _ =>
        one_div_le_one_div_of_le hm' (by exact_mod_cast Nat.le_add_right m j)
    _ = _ := by simp [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

example : (∑ m ∈ Finset.Icc (2 : ℕ) 2, (1 : ℝ) / ((m : ℝ)*((m : ℝ)+1))) =
    (reciprocal_window 1 2 - reciprocal_window 1 3) / (1 : ℝ) :=
  shifted_reciprocal_tail_identity 1 1 1 (by norm_num)
/- @end_donor -/

open scoped Classical

namespace SharpBounds

/-- Locked CrowdSharp Wave 9 Constant Specification (`w9-telescoping-rational-tail-step-4-cutoff-23` — Analytic Number Theory · Explicit Remainder Tails):
    All-Horizon Shifted Reciprocal Tail Constant ∑_{m>23} 1/(m(m+4)) (Step r = 4).
    Exact supremum over all M ∈ ℕ of ∑_{m=24}^M 1/(m(m+4)): partial-fraction telescoping yields (1/4)∑_{j=1}^4 1/(23+j) = 11033/280800, strictly sharpening the integral majorant 1/23. -/
def target_pred (C : ℝ) : Prop :=
  0 < C ∧ ∀ M : ℕ,
    (∑ m ∈ Finset.Icc (24) M, (1 : ℝ) / (((m : ℝ)) * ((m : ℝ) + (4 : ℝ)))) ≤ C

end SharpBounds

namespace SharpBounds
private theorem tail_exact_initial_window : reciprocal_window 4 24 / (4 : ℝ) = (11033/280800 : ℝ) := by
  norm_num [reciprocal_window, Finset.sum_range_succ]

private theorem tail_exact_finite (k : ℕ) :
    (∑ m ∈ Finset.Icc (24 : ℕ) (23+k), (1 : ℝ) / ((m : ℝ)*((m : ℝ)+(4 : ℝ)))) =
      (reciprocal_window 4 24 - reciprocal_window 4 (23+k+1)) / (4 : ℝ) := by
  simpa only [Nat.reduceAdd, Nat.cast_one, Nat.cast_ofNat] using
    shifted_reciprocal_tail_identity 4 23 k (by norm_num)

theorem target_bound : target_pred (11033/280800 : ℝ) := by
  refine ⟨by norm_num, ?_⟩
  intro M
  by_cases hM : M < 23
  · norm_num [Finset.Icc_eq_empty (by omega : ¬ 24 ≤ M)]
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt hM)
    rw [tail_exact_finite k, sub_div, tail_exact_initial_window]
    apply sub_le_self
    unfold reciprocal_window
    positivity

theorem lower_bound_for_any_valid_constant (C : ℝ) (hc : target_pred C) : (11033/280800 : ℝ) ≤ C := by
  by_contra! hn
  obtain ⟨k,hk⟩ := exists_nat_gt ((1:ℝ) / ((11033/280800 : ℝ) - C))
  have hk' : (k : ℝ) ≤ (((23+k+1 : ℕ) : ℝ)) := by exact_mod_cast (by omega : k ≤ 23+k+1)
  have hsmall : (1 : ℝ) / (((23+k+1 : ℕ) : ℝ)) < (11033/280800 : ℝ) - C := by
    simpa only [one_div, inv_inv] using
      one_div_lt_one_div_of_lt (one_div_pos.mpr (sub_pos.mpr hn)) (hk.trans_le hk')
  have hwnd : reciprocal_window 4 (23+k+1) / (4 : ℝ) ≤ 1 / (((23+k+1 : ℕ) : ℝ)) := by
    apply (div_le_iff₀ (by norm_num : 0 < (4 : ℝ))).2
    have h := reciprocal_window_le 4 (23+k+1) (by omega)
    norm_num only [Nat.cast_one, Nat.cast_ofNat] at h
    simpa only [mul_comm] using h
  have htail := hc.2 (23+k)
  rw [tail_exact_finite k, sub_div, tail_exact_initial_window] at htail
  exact (not_lt_of_ge (sub_le_comm.mp htail)) (hwnd.trans_lt hsmall)

end SharpBounds

#print axioms SharpBounds.target_bound
#print axioms SharpBounds.lower_bound_for_any_valid_constant
