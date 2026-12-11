module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.NumberTheory.Divisors
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Simproc.Divisors

@[expose] public section

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/ja/b141-jacobi-r4-n6/ (exclude .lake/) -/


namespace SharpBounds

/-- Jacobi Four-Square Count r₄(6) (n = 6). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ ((8 * ∑ d ∈ Finset.filter (fun d => ¬(4 ∣ d)) (Nat.divisors 6), d : ℕ) : ℝ)

theorem target_bound : target_pred (96) := by
  simp only [target_pred, Nat.divisors_ofNat]
  norm_num [Finset.filter_insert, Finset.filter_singleton, Finset.sum_insert, Finset.sum_singleton,
    Finset.mem_insert, Finset.mem_singleton]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
