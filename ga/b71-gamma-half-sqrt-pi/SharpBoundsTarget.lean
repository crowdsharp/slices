module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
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
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/ga/b71-gamma-half-sqrt-pi/ (exclude .lake/) -/


namespace SharpBounds

/-- Euler Gamma value `Real.Gamma (1/2) ≥ C` (exact `√π ≈ 1.772453`). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  let x : ℝ := (1 : ℝ) / 2
  (∑ j ∈ Finset.range 19, (1 : ℕ)) = 19 ∧
  (C ≤ Real.Gamma x)

theorem target_bound : target_pred (1772453 / 1000000) := by
  dsimp only [target_pred]
  constructor
  · norm_num [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
  · rw [Real.Gamma_one_half_eq]
    apply Real.le_sqrt_of_sq_le
    have h := Real.pi_gt_d6
    norm_num
    linarith only [h]

end SharpBounds

#print axioms SharpBounds.target_bound
