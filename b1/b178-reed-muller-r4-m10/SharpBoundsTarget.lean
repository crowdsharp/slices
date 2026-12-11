module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Tactic.NormNum

@[expose] public section

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/re/b178-reed-muller-r4-m10/ (exclude .lake/) -/


namespace SharpBounds

/-- Reed–Muller Code Dimension RM(4, 10) (order r = 4, vars m = 10). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ ((∑ i ∈ Finset.range (4 + 1), Nat.choose 10 i : ℕ) : ℝ)

set_option maxRecDepth 2048 in
set_option maxHeartbeats 400000 in
theorem target_bound : target_pred (386) := by
  unfold target_pred
  have hc : (∑ i ∈ Finset.range (4 + 1), Nat.choose 10 i) = 386 := by
    norm_num [Finset.sum_range_succ, Nat.choose_eq_descFactorial_div_factorial,
      Nat.descFactorial_succ, Nat.descFactorial_zero, Nat.factorial_succ, Nat.factorial_zero]
  rw [hc]
  norm_num

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
