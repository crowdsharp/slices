module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.NumberTheory.Divisors
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Simproc.Divisors

@[expose] public section

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/di/b91-divisor-count-1260/ (exclude .lake/) -/


namespace SharpBounds

/-- Highly Composite Divisor Count d(1260) ≥ C (Exact 36) (Highly composite checkpoint n = 1260). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ ((Nat.divisors 1260).card : ℝ)

theorem target_bound : target_pred (36) := by
  simp only [target_pred, Nat.divisors_ofNat] <;>
    norm_num [Finset.card_insert_of_notMem, Finset.card_singleton, Finset.mem_insert, Finset.mem_singleton]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
