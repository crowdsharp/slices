module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Card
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
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/co/b75-congruence-lattice-z60/ (exclude .lake/) -/


namespace SharpBounds

/-- Number of congruences of `ℤ/60ℤ` equals `|Nat.divisors 60| = 12 ≥ C`. -/
noncomputable def target_pred (C : ℝ) : Prop :=
  let n : ℕ := 60
  (∑ j ∈ Finset.range 22, (1 : ℕ)) = 22 ∧
  (C ≤ ((Nat.divisors n).card : ℝ))

theorem target_bound : target_pred (12) := by
  simp only [target_pred, Nat.divisors_ofNat] <;>
    norm_num [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Finset.card_insert_of_notMem,
      Finset.card_singleton, Finset.mem_insert, Finset.mem_singleton]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
