module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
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
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/ma/b55-machin-pi-identity/ (exclude .lake/) -/


namespace SharpBounds

/-- Airtight Mathlib-bound spec for Machin's Formula:
    `|4 arctan(1/5) - arctan(1/239) - π/4| ≤ C` (exact `C = 0`). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  (∀ x ∈ Set.Icc (0 : ℝ) 1, Real.tan (Real.arctan x) = x) ∧
  |4 * Real.arctan ((1 : ℝ) / 5) - Real.arctan ((1 : ℝ) / 239) - Real.pi / 4| ≤ C

theorem target_bound : target_pred (0) := by
  unfold target_pred
  constructor
  · intro x _
    exact Real.tan_arctan x
  · simpa only [one_div, Real.four_mul_arctan_inv_5_sub_arctan_inv_239, sub_self, abs_zero, le_refl]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
