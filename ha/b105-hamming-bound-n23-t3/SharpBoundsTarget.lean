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
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/ha/b105-hamming-bound-n23-t3/ (exclude .lake/) -/


namespace SharpBounds

/-- Binary Hamming Sphere-Packing Bound A₂(23, 7) ≤ C (Bound 4096) (Sphere-packing upper bound for 3-error-correcting binary codes of length 23). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  ((2 ^ 23 / (∑ i ∈ Finset.range 4, Nat.choose 23 i) : ℕ) : ℝ) ≤ C

theorem target_bound : target_pred (4096) := by
  norm_num [target_pred, Finset.sum_range_succ, Finset.sum_range_zero,
    Nat.choose_eq_descFactorial_div_factorial, Nat.descFactorial_succ, Nat.descFactorial_zero,
    Nat.factorial_succ, Nat.factorial_zero]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
