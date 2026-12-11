import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/ga/b43-gabcke-phi0-midpoint-value-upper/ (exclude .lake/) -/


namespace SharpBounds

/-- Riemann–Siegel Leading Remainder Coefficient Ψ(1/2) = cos(2π(1/4 − 1/2 − 1/16)) / cos(π) ≤ C (`cos(2 * pi * (1/4 - 1/2 - 1/16)) / cos(pi) = sin(pi / 8) <= C  (2/5 = 0.40 -> 0.38268343...)`). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  let p : ℝ := (1 : ℝ) / 2
  (∑ j ∈ Finset.range 13, (1 : ℕ)) = 13 ∧
  (Real.cos (2 * Real.pi * (p ^ 2 - p - (1 : ℝ) / 16)) / Real.cos (2 * Real.pi * p) ≤ C)

theorem target_bound : target_pred (382683433/1000000000) := by
  dsimp only [target_pred]
  refine ⟨by norm_num, ?_⟩
  rw [show 2 * Real.pi * ((1/2 : ℝ)^2 - 1/2 - 1/16) = -(Real.pi - 3*Real.pi/8) by ring,
    show 2 * Real.pi * (1/2) = Real.pi by ring, Real.cos_neg, Real.cos_pi_sub, Real.cos_pi,
    neg_div_neg_eq, div_one, ← Real.sin_pi_div_two_sub,
    show Real.pi/2 - 3*Real.pi/8 = Real.pi/8 by ring, Real.sin_pi_div_eight]
  have hs : (1.41421356237309 : ℝ) ≤ Real.sqrt 2 := by
    have h := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
    nlinarith only [h,Real.sqrt_nonneg (2:ℝ)]
  have hs' : (Real.sqrt (2 - Real.sqrt 2))^2 = 2 - Real.sqrt 2 := by
    apply Real.sq_sqrt
    have h := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
    nlinarith only [h,Real.sqrt_nonneg (2:ℝ)]
  nlinarith only [hs,hs',Real.sqrt_nonneg (2-Real.sqrt 2)]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
