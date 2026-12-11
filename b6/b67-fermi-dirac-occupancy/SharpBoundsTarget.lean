module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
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
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/fe/b67-fermi-dirac-occupancy/ (exclude .lake/) -/


namespace SharpBounds

/-- Fermi–Dirac Pauli occupation ceiling `1 / (Real.exp x + 1) ≤ C` for all `x : ℝ` (`C = 1`). -/
def target_pred (C : ℝ) : Prop :=
  0 < C ∧ ∀ x : ℝ, 1 / (Real.exp x + 1) ≤ C

theorem target_bound : target_pred (1) := by
  refine ⟨by norm_num,?_⟩
  intro x
  apply (div_le_iff₀ (by positivity : 0 < Real.exp x+1)).mpr
  linarith only [Real.exp_pos x]

end SharpBounds

#print axioms SharpBounds.target_bound
