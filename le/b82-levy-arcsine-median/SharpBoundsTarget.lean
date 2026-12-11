import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith.Frontend
import Mathlib.Tactic.NormNum.Ineq
import Mathlib.Tactic.Ring.RingNF

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under le/b82-levy-arcsine-median/ (exclude .lake/) -/


namespace SharpBounds

/-- Lévy arcsine CDF at `x = 1/2`: `(2 / π) * Real.arcsin (1 / Real.sqrt 2) = 1/2 ≥ C`. -/
noncomputable def target_pred (C : ℝ) : Prop :=
  let m : ℝ := (2 / Real.pi) * Real.arcsin (1 / Real.sqrt 2)
  (∑ j ∈ Finset.range 7, (1 : ℕ)) = 7 ∧
  (C ≤ m)

theorem target_bound : target_pred (1/2) := by
  unfold target_pred
  constructor
  · norm_num [Finset.sum_const]
  · have hsqrt : (1 : ℝ) / Real.sqrt 2 = Real.sqrt 2 / 2 := by
      apply (div_eq_div_iff (Real.sqrt_pos.2 (by norm_num)).ne' (by norm_num)).2
      nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
    have hinv : Real.arcsin (Real.sin (Real.pi / 4)) = Real.pi / 4 :=
      Real.arcsin_sin (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
    rw [hsqrt, ← Real.sin_pi_div_four, hinv]
    have h : 2 / Real.pi * (Real.pi / 4) = 1 / 2 := by
      field_simp [Real.pi_ne_zero]
      <;> ring
    rw [h]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
