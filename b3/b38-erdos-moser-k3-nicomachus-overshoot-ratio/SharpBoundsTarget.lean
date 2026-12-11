import Mathlib.Basic.Real.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/er/b38-erdos-moser-k3-nicomachus-overshoot-ratio/ (exclude .lake/) -/


namespace SharpBounds

/-- Cubic Erdős–Moser Overshoot Ratio (∑_{j=1}^{m−1} j³) / m³ ≥ C for All m ≥ 6 (`inf_{m >= 6} (sum_{j=1}^{m-1} j^3) / m^3 >= C  (225 / 216 = 25 / 24 = 1.041667... at m = 6)`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ m : ℕ, 6 ≤ m → C * ((m : ℝ) ^ 3) ≤ ((Finset.Icc 1 (m - 1)).sum (fun j => (j : ℝ) ^ 3))

private theorem sum_ico_from_one {A : Type*} [AddCommMonoid A]
    (f : ℕ → A) (h : f 0 = 0) (m : ℕ) :
    (∑ j ∈ Finset.Ico 1 m, f j) = ∑ j ∈ Finset.range m, f j := by
  apply Finset.sum_subset
  · intro j hj
    exact Finset.mem_range.mpr (Finset.mem_Ico.mp hj).2
  · intro j hj hn
    have hj' := Finset.mem_range.mp hj
    have hz : j = 0 := by
      by_contra hne
      exact hn (Finset.mem_Ico.mpr ⟨by omega, hj'⟩)
    simpa only [hz] using h

private theorem sum_cube_four (m : ℕ) :
    4 * (∑ j ∈ Finset.range m, (j : ℝ)^3) = (m : ℝ)^2*((m : ℝ)-1)^2 := by
  induction m with
  | zero => norm_num
  | succ m ih =>
    rw [Finset.sum_range_succ, mul_add, ih, Nat.cast_succ]
    ring

theorem target_bound : target_pred (25/24) := by
  intro m hm
  rw [show Finset.Icc 1 (m - 1) = Finset.Ico 1 m by
    ext j; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega]
  rw [sum_ico_from_one (fun j => (j : ℝ)^3) (by norm_num)]
  have hs := sum_cube_four m
  have hm6 : (6 : ℝ) ≤ m := by exact_mod_cast hm
  have hq := mul_nonneg (show (0 : ℝ) ≤ m - 6 by linarith)
    (show (0 : ℝ) ≤ 6*(m : ℝ)-1 by linarith)
  have hp : 25*(m : ℝ) ≤ 6*((m : ℝ)-1)^2 := by nlinarith only [hq]
  have hh := mul_le_mul_of_nonneg_left hp (sq_nonneg (m : ℝ))
  nlinarith only [hs, hh]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
