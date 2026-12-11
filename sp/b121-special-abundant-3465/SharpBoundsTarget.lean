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
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/sp/b121-special-abundant-3465/ (exclude .lake/) -/


namespace SharpBounds

/-- Fourth Odd Abundant Number 3465: Abundance σ(3465) - 2·3465 ≥ C (Exact 558) (Exact abundance of Fourth Odd Abundant Number 3465). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  (2 * 3465 < ∑ d ∈ Nat.divisors 3465, d) ∧ C ≤ (((∑ d ∈ Nat.divisors 3465, d) - 2 * 3465 : ℕ) : ℝ)

theorem target_bound : target_pred (558) := by
  simp only [target_pred, Nat.divisors_ofNat] <;>
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.mem_insert, Finset.mem_singleton]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
