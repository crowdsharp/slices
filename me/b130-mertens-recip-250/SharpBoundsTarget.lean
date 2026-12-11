module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Prime

@[expose] public section

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/me/b130-mertens-recip-250/ (exclude .lake/) -/


namespace SharpBounds

/-- Mertens Prime Reciprocal Sum ∑_{p≤250} 1/p ≥ C (≈ 1.9797) (Prime reciprocal partial sum up to N = 250). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ ∑ p ∈ Finset.filter Nat.Prime (Finset.Icc 1 250), (1 : ℝ) / (p : ℝ)

set_option maxRecDepth 2048 in
set_option maxHeartbeats 400000 in
theorem target_bound : target_pred (1979 / 1000) := by
  unfold target_pred
  let s : Finset ℕ := {2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241}
  have hs : s ⊆ Finset.filter Nat.Prime (Finset.Icc 1 250) := by
    intro p hp
    simp only [s, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num [Finset.mem_filter, Finset.mem_Icc]
  calc
    _ ≤ ∑ p ∈ s, (1 : ℝ) / (p : ℝ) := by
      norm_num [s, Finset.sum_insert, Finset.sum_singleton, Finset.mem_insert, Finset.mem_singleton]
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hs
      (fun p _ _ => div_nonneg (by norm_num) (Nat.cast_nonneg p))

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
