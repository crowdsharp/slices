module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Prime
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/pr/b42-pretentious-dist-sq-1-chi4-x50/ (exclude .lake/) -/


namespace SharpBounds

/-- Granville–Soundararajan Pretentious Distance Squared D(1, χ₄; 50)² = ∑_{p≤50} (1 − χ₄(p))/p ≥ C (`D(1, chi_4; 50)^2 = sum_{3 <= p <= 50 prime} (1 - chi_4(p)) / p >= C  (7/5 = 1.40 -> 1.47999976...)`). -/
def target_pred (C : ℝ) : Prop :=
  C ≤ (((Finset.Icc 3 50).filter (fun p => Nat.Prime p ∧ p % 4 = 3)).sum (fun p => (2 : ℝ) / (p : ℝ)))

theorem target_bound : target_pred (9360155632 / 6324430497) := by
  unfold target_pred
  let s : Finset ℕ := {3, 7, 11, 19, 23, 31, 43, 47}
  have hs : s ⊆ (Finset.Icc 3 50).filter (fun p => Nat.Prime p ∧ p % 4 = 3) := by
    intro p hp
    simp only [s, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num [Finset.mem_filter, Finset.mem_Icc]
  have hsum : (∑ p ∈ s, (2:ℝ) / (p:ℝ)) = (9360155632/6324430497:ℝ) := by
    norm_num [s, Finset.sum_insert, Finset.sum_singleton, Finset.mem_insert, Finset.mem_singleton]
  have hle : (∑ p ∈ s, (2:ℝ) / (p:ℝ)) ≤ ∑ p ∈ ((Finset.Icc 3 50).filter (fun p => Nat.Prime p ∧ p % 4 = 3)), (2:ℝ) / (p:ℝ) :=
    Finset.sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => by positivity)
  rw [hsum] at hle
  linarith only [hle]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
