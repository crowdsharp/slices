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
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/te/b135-ternary-necklace-n9/ (exclude .lake/) -/


namespace SharpBounds

/-- Ternary Necklace Count N₃(9) ≥ C (Exact 2195) (Cyclic equivalence classes of length-9 ternary strings). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ (((∑ d ∈ Nat.divisors 9, Nat.totient d * 3 ^ (9 / d)) / 9 : ℕ) : ℝ)

theorem target_bound : target_pred (2194) := by
  have h1 : Nat.totient 1 = 1 := by rfl
  have h3 : Nat.totient 3 = 2 := by rfl
  have h9 : Nat.totient 9 = 6 := by rfl
  simp only [target_pred, Nat.divisors_ofNat] <;>
    norm_num [h1, h3, h9, Finset.sum_insert, Finset.sum_singleton, Finset.mem_insert, Finset.mem_singleton]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
