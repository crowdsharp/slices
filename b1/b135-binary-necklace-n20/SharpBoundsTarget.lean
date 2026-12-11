module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Nat.Totient
public import Mathlib.NumberTheory.Divisors
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Simproc.Divisors

@[expose] public section

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/bi/b135-binary-necklace-n20/ (exclude .lake/) -/


namespace SharpBounds

/-- Binary Necklace Count N₂(20) ≥ C (Exact 52488) (Cyclic equivalence classes of length-20 binary strings). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ (((∑ d ∈ Nat.divisors 20, Nat.totient d * 2 ^ (20 / d)) / 20 : ℕ) : ℝ)

theorem target_bound : target_pred (52488) := by
  have h1 : Nat.totient 1 = 1 := by rfl
  have h2 : Nat.totient 2 = 1 := by rfl
  have h4 : Nat.totient 4 = 2 := by rfl
  have h5 : Nat.totient 5 = 4 := by rfl
  have h10 : Nat.totient 10 = 4 := by rfl
  have h20 : Nat.totient 20 = 8 := by rfl
  simp only [target_pred, Nat.divisors_ofNat] <;>
    norm_num [h1, h2, h4, h5, h10, h20, Finset.sum_insert, Finset.sum_singleton, Finset.mem_insert, Finset.mem_singleton]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
