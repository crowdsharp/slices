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
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/do/b67-doppler-nonrelativistic-bound/ (exclude .lake/) -/


namespace SharpBounds

/-- Relativistic Doppler blueshift lower bound `(1 + β) / (1 - β) ≥ C` for `0 ≤ β < 1` (`C = 1`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ β : ℝ, 0 ≤ β → β < 1 → C ≤ (1 + β) / (1 - β)

theorem target_bound : target_pred (1) := by
  intro x hx h₁
  apply (le_div_iff₀ (sub_pos.mpr h₁)).mpr
  linarith only [hx]

end SharpBounds

#print axioms SharpBounds.target_bound
