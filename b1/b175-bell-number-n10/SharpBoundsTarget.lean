module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Tactic.NormNum

@[expose] public section

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/be/b175-bell-number-n10/ (exclude .lake/) -/


namespace SharpBounds

/-- Bell Set-Partition Number B_10 (n = 10). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ ((∑ k ∈ Finset.range (10 + 1), (∑ j ∈ Finset.range (k + 1), ((-1 : ℤ) ^ (k - j)) * (Nat.choose k j : ℤ) * (j : ℤ) ^ 10) / (Nat.factorial k : ℤ)) : ℝ)

set_option maxRecDepth 2048 in
set_option maxHeartbeats 400000 in
theorem target_bound : target_pred (115975) := by
  unfold target_pred
  norm_num [Finset.sum_range_succ, Nat.choose_eq_descFactorial_div_factorial,
    Nat.descFactorial_succ, Nat.descFactorial_zero, Nat.factorial_succ, Nat.factorial_zero]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
