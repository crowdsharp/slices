module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.Enumerative.Partition.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

@[expose] public section

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/cl/b59-class-equation-s3/ (exclude .lake/) -/


namespace SharpBounds

/-- Airtight Mathlib-bound spec for Conjugacy Class Count of `S_3` (equals partition count `p(3) ≥ C`). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  let n : ℕ := 3
  C ≤ (Fintype.card (Nat.Partition n) : ℝ)

theorem target_bound : target_pred (3) := by
  dsimp only [target_pred]
  let witnessed : Finset (Nat.Partition 3) := {
    Nat.Partition.ofSums 3 ([1, 1, 1] : List ℕ) (by decide),
    Nat.Partition.ofSums 3 ([1, 2] : List ℕ) (by decide),
    Nat.Partition.ofSums 3 ([3] : List ℕ) (by decide)}
  have hc : witnessed.card = 3 := by decide
  have h : 3 ≤ Fintype.card (Nat.Partition 3) := by
    simpa only [hc] using Finset.card_le_univ witnessed
  exact_mod_cast h

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
