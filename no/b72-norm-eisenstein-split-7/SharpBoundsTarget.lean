module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

@[expose] public section

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/no/b72-norm-eisenstein-split-7/ (exclude .lake/) -/


namespace SharpBounds

/-- Eisenstein splitting witness for `p = 7`: `∃ a b : ℤ, |(a^2 - a*b + b^2 : ℝ) - 7| ≤ C` (`C = 0`). -/
def target_pred (C : ℝ) : Prop :=
  ∃ a b : ℤ, |((a ^ 2 - a * b + b ^ 2 : ℤ) : ℝ) - 7| ≤ C

theorem target_bound : target_pred (0) := by
  exact ⟨3,1,by norm_num⟩

end SharpBounds

#print axioms SharpBounds.target_bound
