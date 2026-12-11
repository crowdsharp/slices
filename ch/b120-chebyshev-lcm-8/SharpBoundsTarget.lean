module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.GCDMonoid.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Tactic.NormNum

@[expose] public section

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/ch/b120-chebyshev-lcm-8/ (exclude .lake/) -/


namespace SharpBounds

/-- Chebyshev Least Common Multiple lcm(1..8) = e^{ψ(8)} ≥ C (Exact 840) (Exact integer Chebyshev exponential ψ(8) = log L_8). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ (((Finset.Icc 1 8).lcm id : ℕ) : ℝ)

theorem target_bound : target_pred (840) := by
  have h : (Finset.Icc (1 : ℕ) 8).lcm id = 840 := by rfl
  norm_num [target_pred, h]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
