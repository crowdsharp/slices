module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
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
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/pr/b100-primorial-p15/ (exclude .lake/) -/


namespace SharpBounds

/-- Exact Primorial p_{15}# = 47# ≥ C (Exact 614889782588491410) (Product of the first 15 primes up to 47). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ ((∏ p ∈ Finset.filter Nat.Prime (Finset.Icc 1 47), p : ℕ) : ℝ)

theorem target_bound : target_pred (614889782588491400) := by
  have h : (∏ p ∈ Finset.filter Nat.Prime (Finset.Icc 1 47), p : ℕ) = 614889782588491410 := by rfl
  norm_num [target_pred, h]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
