module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.Real.Sqrt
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
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/be/b67-bell-chsh-tsirelson-quantum/ (exclude .lake/) -/


namespace SharpBounds

/-- Tsirelson's quantum CHSH correlation value `3*cos(π/4) - cos(3*π/4) ≥ C` (`2√2 ≈ 2.828427`). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  let θ : ℝ := Real.pi / 4
  (∑ j ∈ Finset.range 29, (1 : ℕ)) = 29 ∧
  (C ≤ 3 * Real.cos θ - Real.cos (3 * θ))

theorem target_bound : target_pred (2828427 / 1000000) := by
  dsimp only [target_pred]
  constructor
  · norm_num [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
  · rw [Real.cos_three_mul,Real.cos_pi_div_four]
    have h : Real.sqrt 2 ^ 2 = (2:ℝ) := Real.sq_sqrt (by norm_num)
    have h' := congrArg (fun z : ℝ => z*Real.sqrt 2) h
    have hl : (2828427/2000000:ℝ) ≤ Real.sqrt 2 := Real.le_sqrt_of_sq_le (by norm_num)
    nlinarith only [h',hl]

end SharpBounds

#print axioms SharpBounds.target_bound
