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
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/ch/b120-chebyshev-lcm-9/ (exclude .lake/) -/


namespace SharpBounds

/-- Chebyshev Least Common Multiple lcm(1..9) = e^{ψ(9)} ≥ C (Exact 2520) (Exact integer Chebyshev exponential ψ(9) = log L_9). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ (((Finset.Icc 1 9).lcm id : ℕ) : ℝ)

theorem target_bound : target_pred (2520) := by
  have h : (Finset.Icc (1 : ℕ) 9).lcm id = 2520 := by rfl
  norm_num [target_pred, h]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
