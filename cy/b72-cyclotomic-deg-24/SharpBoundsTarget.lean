module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Nat.Totient
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

@[expose] public section

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/cy/b72-cyclotomic-deg-24/ (exclude .lake/) -/


namespace SharpBounds

/-- Degree `[ℚ(ζ₂₄) : ℚ] = Nat.totient 24 ≥ C` (`C = 8`). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  let n : ℕ := 24
  (∑ j ∈ Finset.range 27, (1 : ℕ)) = 27 ∧
  (C ≤ (Nat.totient n : ℝ))

theorem target_bound : target_pred (8) := by
  dsimp only [target_pred]
  have h : Nat.totient 24 = 8 := by decide
  norm_num [h,Finset.sum_const,Finset.card_range,nsmul_eq_mul]

end SharpBounds

#print axioms SharpBounds.target_bound
