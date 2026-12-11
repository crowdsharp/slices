module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Choose.Sum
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
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/ho/b195-hockey-col3-n16/ (exclude .lake/) -/


namespace SharpBounds

/-- Hockey-Stick Column-3 Sum ∑_{j=3}^16 C(j, 3) (n = 16). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ ((∑ j ∈ Finset.Icc 3 16, Nat.choose j 3 : ℕ) : ℝ)

theorem target_bound : target_pred (2380) := by
  unfold target_pred
  rw [Nat.sum_Icc_choose]
  norm_num [Nat.choose_eq_descFactorial_div_factorial, Nat.descFactorial_succ,
    Nat.descFactorial_zero, Nat.factorial_succ, Nat.factorial_zero]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
