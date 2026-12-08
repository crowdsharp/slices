module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Tactic.NormNum

@[expose] public section

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/st/b123-stirling1-n12-k2/ (exclude .lake/) -/


namespace SharpBounds

/-- Unsigned Stirling First Kind c(12, 2) ≥ C (Exact 120543840) (Permutations of [12] with exactly 2 disjoint cycles). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ ((∑ j ∈ Finset.Icc 1 (12 - 1), Nat.factorial (12 - 1) / j : ℕ) : ℝ)

theorem target_bound : target_pred (120543840) := by
  unfold target_pred
  have h : (∑ j ∈ Finset.Icc 1 (12 - 1), Nat.factorial (12 - 1) / j : ℕ) = 120543840 := by
    rfl
  rw [h] <;> norm_num

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
