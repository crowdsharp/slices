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
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/ke/b67-kepler-third-law-scale/ (exclude .lake/) -/


namespace SharpBounds

/-- Kepler's third law scaling `(2*a)^3 / a^3 ≥ C` for all `a > 0` (`C = 8`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ a : ℝ, 0 < a → C ≤ (2 * a) ^ 3 / a ^ 3

theorem target_bound : target_pred (8) := by
  intro a ha
  field_simp [ha.ne'] <;> ring_nf <;> exact le_rfl

end SharpBounds

#print axioms SharpBounds.target_bound
