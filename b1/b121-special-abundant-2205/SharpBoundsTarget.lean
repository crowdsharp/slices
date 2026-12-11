module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.NumberTheory.Divisors
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Simproc.Divisors

@[expose] public section

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/sp/b121-special-abundant-2205/ (exclude .lake/) -/


namespace SharpBounds

/-- Third Odd Abundant Number 2205: Abundance σ(2205) - 2·2205 ≥ C (Exact 36) (Exact abundance of Third Odd Abundant Number 2205). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  (2 * 2205 < ∑ d ∈ Nat.divisors 2205, d) ∧ C ≤ (((∑ d ∈ Nat.divisors 2205, d) - 2 * 2205 : ℕ) : ℝ)

theorem target_bound : target_pred (36) := by
  simp only [target_pred, Nat.divisors_ofNat] <;>
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.mem_insert, Finset.mem_singleton]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
