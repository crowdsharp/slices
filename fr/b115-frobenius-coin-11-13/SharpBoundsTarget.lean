module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Prime

@[expose] public section

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/fr/b115-frobenius-coin-11-13/ (exclude .lake/) -/


namespace SharpBounds

/-- Sylvester Frobenius Coin Number g(11, 13) = 119 ≥ C (Largest integer not representable as 11x + 13y (x,y ≥ 0)). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  Nat.Coprime 11 13 ∧ (¬∃ x y : ℕ, 11 * x + 13 * y = 119) ∧ C ≤ (119 : ℝ)

theorem target_bound : target_pred (119) := by
  unfold target_pred
  refine ⟨by decide, ?_, by norm_num⟩
  rintro ⟨x, y, h⟩
  have hy : y ≤ 9 := by omega
  interval_cases y <;> omega

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
