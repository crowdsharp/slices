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
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/am/b121-amicable-5020-5564/ (exclude .lake/) -/


namespace SharpBounds

/-- Amicable Pair (5020, 5564): σ(5020) = σ(5564) = 10584 (Classical amicable pair (5020, 5564)). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  (∑ d ∈ Nat.divisors 5020, d = 5020 + 5564) ∧ (∑ d ∈ Nat.divisors 5564, d = 5020 + 5564) ∧ (5020 : ℝ) ≤ C

theorem target_bound : target_pred (5030) := by
  simp only [target_pred, Nat.divisors_ofNat] <;>
    norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.mem_insert, Finset.mem_singleton]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
