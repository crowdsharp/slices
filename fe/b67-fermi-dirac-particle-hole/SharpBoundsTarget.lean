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
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/fe/b67-fermi-dirac-particle-hole/ (exclude .lake/) -/


namespace SharpBounds

/-- Fermi–Dirac particle-hole symmetry `1/(exp x + 1) + 1/(exp (-x) + 1) ≥ C` (`C = 1`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ x : ℝ, C ≤ 1 / (Real.exp x + 1) + 1 / (Real.exp (-x) + 1)

theorem target_bound : target_pred (1) := by
  intro x
  let z := Real.exp x
  have hz : 0 < z := Real.exp_pos x
  rw [Real.exp_neg]
  change (1:ℝ) ≤ 1/(z+1)+1/(z⁻¹+1)
  have h₁ : z+1 ≠ 0 := by positivity
  have h₂ : z⁻¹+1 ≠ 0 := by positivity
  field_simp [hz.ne',h₁,h₂]
  <;> ring_nf <;> exact le_rfl

end SharpBounds

#print axioms SharpBounds.target_bound
