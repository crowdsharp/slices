module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

@[expose] public section

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/tr/b182-trailing-zeros-fact-n45/ (exclude .lake/) -/


namespace SharpBounds

/-- Trailing Decimal Zeros of 45! (v₅(45!)) (n = 45). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ ((∑ k ∈ Finset.Icc 1 45, 45 / 5 ^ k : ℕ) : ℝ)

theorem target_bound : target_pred (10) := by
  unfold target_pred
  have inc : Finset.Icc (1:ℕ) 2 ⊆ Finset.Icc 1 45 := by
    intro k hk
    obtain ⟨lo,hi⟩ := Finset.mem_Icc.mp hk
    exact Finset.mem_Icc.mpr ⟨lo,by omega⟩
  have hsmall : (∑ k ∈ Finset.Icc 1 2, 45 / 5 ^ k : ℕ) = 10 := by
    rw [show Finset.Icc (1:ℕ) 2 = Finset.Ico 1 3 by decide, Finset.sum_Ico_eq_sum_range]
    norm_num [Finset.sum_range_succ]
  have hle : (∑ k ∈ Finset.Icc 1 2, 45 / 5 ^ k : ℕ) ≤
      ∑ k ∈ Finset.Icc 1 45, 45 / 5 ^ k :=
    Finset.sum_le_sum_of_subset_of_nonneg inc (fun _ _ _ => Nat.zero_le _)
  rw [hsmall] at hle
  exact_mod_cast hle

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
