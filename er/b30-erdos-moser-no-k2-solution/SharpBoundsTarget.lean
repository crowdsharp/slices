import Mathlib.Basic.Real.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.IntervalCases
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (B : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/er/b30-erdos-moser-no-k2-solution/ (exclude .lake/) -/


namespace SharpBounds

/-- Exclusion of `k = 2` Erdős–Moser solutions `∑_{j=1}^{m-1} j² = m²` for all `2 ≤ m ≤ B`. -/
def target_pred (B : ℝ) : Prop :=
  2 ≤ B ∧ ∀ m : ℕ, 2 ≤ m → (m : ℝ) ≤ B → (∑ j ∈ Finset.Ico 1 m, j ^ 2) ≠ m ^ 2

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

private theorem sum_square_six (m : ℕ) :
    6 * (∑ j ∈ Finset.range m, (j : ℤ)^2) = (m : ℤ) * ((m : ℤ)-1) * (2*(m : ℤ)-1) := by
  induction m with
  | zero => norm_num
  | succ m ih =>
    rw [Finset.sum_range_succ, mul_add, ih, Nat.cast_succ]
    ring

theorem target_bound : target_pred (1000000) := by
  refine ⟨by norm_num, ?_⟩
  intro m hm _ he
  rw [sum_ico_from_one (fun j : ℕ => j ^ 2) (by norm_num)] at he
  have hs := sum_square_six m
  have hz : (∑ j ∈ Finset.range m, (j : ℤ)^2) = (m : ℤ)^2 := by
    have h := congrArg (fun a : ℕ => (a : ℤ)) he
    push_cast at h
    exact h
  rw [hz] at hs
  have hmz : (m : ℤ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
  have hfac : (m : ℤ) * (((m : ℤ)-1)*(2*(m : ℤ)-1)-6*(m : ℤ)) = 0 := by
    linarith only [hs]
  have hzero := (mul_eq_zero.mp hfac).resolve_left hmz
  by_cases h5 : 5 ≤ m
  · have hpos : 0 ≤ ((m : ℤ)-5)*(2*(m : ℤ)+1) := by
      have hc : (5 : ℤ) ≤ m := by exact_mod_cast h5
      apply mul_nonneg <;> omega
    nlinarith only [hzero, hpos]
  · interval_cases m <;> norm_num at hzero

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
