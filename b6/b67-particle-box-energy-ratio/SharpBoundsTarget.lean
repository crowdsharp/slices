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
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/pa/b67-particle-box-energy-ratio/ (exclude .lake/) -/


namespace SharpBounds

/-- 1D infinite square well ratio `E_2 / E_1 = 2^2 / 1^2 ≥ C` (`C = 4`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ E1 : ℝ, 0 < E1 → C ≤ (4 * E1) / E1

theorem target_bound : target_pred (4) := by
  intro e he
  apply (le_div_iff₀ he).mpr
  exact le_rfl

end SharpBounds

#print axioms SharpBounds.target_bound
