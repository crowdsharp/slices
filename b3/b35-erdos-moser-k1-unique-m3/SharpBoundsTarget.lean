import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Order.Interval.Finset.Nat

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/er/b35-erdos-moser-k1-unique-m3/ (exclude .lake/) -/


namespace SharpBounds

/-- Unique Base m ≥ 2 Solving the Linear Erdős–Moser Case 1¹ + 2¹ + ⋯ + (m − 1)¹ = m¹ (`Unique m >= 2 with sum_{j=1}^{m-1} j = m is m = C = 3`). -/
def target_pred (C : ℝ) : Prop :=
  (∃ m : ℕ, 2 ≤ m ∧ (m : ℝ) = C ∧ (Finset.Ico 1 m).sum (fun j => j) = m) ∧ ∀ m : ℕ, 2 ≤ m → (Finset.Ico 1 m).sum (fun j => j) = m → (m : ℝ) ≤ C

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

theorem target_bound : target_pred (3) := by
  refine ⟨⟨3, by decide, rfl, by decide⟩, ?_⟩
  intro m hm he
  rw [sum_ico_from_one (fun j : ℕ => j) rfl] at he
  have htwice := Finset.sum_range_id_mul_two m
  rw [he] at htwice
  have hm2 := Nat.eq_of_mul_eq_mul_left (by omega : 0 < m) htwice
  have h3 : m = 3 := by omega
  rw [h3]
  rfl

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
