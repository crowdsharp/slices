module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Prime

@[expose] public section

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/se/b115-semigroup-genus-11-13/ (exclude .lake/) -/


namespace SharpBounds

/-- Sylvester Semigroup Genus ⟨11, 13⟩ = (11-1)(13-1)/2 ≥ C (Exact 60) (Exact count of positive integers not representable by 11 and 13). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  Nat.Coprime 11 13 ∧ C ≤ (((11 - 1) * (13 - 1) / 2 : ℕ) : ℝ)

theorem target_bound : target_pred (60) := by
  unfold target_pred
  constructor
  · decide
  · norm_num

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
