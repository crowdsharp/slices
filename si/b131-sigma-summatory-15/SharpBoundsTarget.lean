module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Tactic.NormNum

@[expose] public section

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/si/b131-sigma-summatory-15/ (exclude .lake/) -/


namespace SharpBounds

/-- Sum-of-Divisors Summatory S(15) = ∑_{n≤15} σ(n) ≥ C (Exact 189) (Exact summatory σ(n) checkpoint approaching (π²/12)·15²). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ ((∑ k ∈ Finset.Icc 1 15, k * (15 / k) : ℕ) : ℝ)

theorem target_bound : target_pred (189) := by
  unfold target_pred
  have h1 : (∑ k ∈ Finset.Ico 1 16, k * (15 / k) : ℕ) = 189 := by rfl
  rw [← Finset.Ico_add_one_right_eq_Icc, show (15 : ℕ) + 1 = 16 by rfl]
  norm_num [h1]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
