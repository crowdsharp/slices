module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Nat.Totient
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
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/te/b135-ternary-necklace-n10/ (exclude .lake/) -/


namespace SharpBounds

/-- Ternary Necklace Count N₃(10) ≥ C (Exact 5934) (Cyclic equivalence classes of length-10 ternary strings). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ (((∑ d ∈ Nat.divisors 10, Nat.totient d * 3 ^ (10 / d)) / 10 : ℕ) : ℝ)

theorem target_bound : target_pred (5933) := by
  have h1 : Nat.totient 1 = 1 := by rfl
  have h2 : Nat.totient 2 = 1 := by rfl
  have h5 : Nat.totient 5 = 4 := by rfl
  have h10 : Nat.totient 10 = 4 := by rfl
  simp only [target_pred, Nat.divisors_ofNat] <;>
    norm_num [h1, h2, h5, h10, Finset.sum_insert, Finset.sum_singleton, Finset.mem_insert, Finset.mem_singleton]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
