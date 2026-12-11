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
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/bi/b135-binary-necklace-n14/ (exclude .lake/) -/


namespace SharpBounds

/-- Binary Necklace Count N₂(14) ≥ C (Exact 1182) (Cyclic equivalence classes of length-14 binary strings). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ (((∑ d ∈ Nat.divisors 14, Nat.totient d * 2 ^ (14 / d)) / 14 : ℕ) : ℝ)

theorem target_bound : target_pred (1182) := by
  have h1 : Nat.totient 1 = 1 := by rfl
  have h2 : Nat.totient 2 = 1 := by rfl
  have h7 : Nat.totient 7 = 6 := by rfl
  have h14 : Nat.totient 14 = 6 := by rfl
  simp only [target_pred, Nat.divisors_ofNat] <;>
    norm_num [h1, h2, h7, h14, Finset.sum_insert, Finset.sum_singleton, Finset.mem_insert, Finset.mem_singleton]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
