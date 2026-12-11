/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/be/b46-bellard-binary-pi-3term-tail-error/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Analysis.Real.Pi.Bounds

namespace SharpBounds

/-- Bellard Fast Binary BBP π Formula 3-Term Error |π − S₂^{Bellard}| ≤ C (≈ 5.22578 × 10⁻¹¹ After n = 0..2!) (`|pi - (1/64)*sum_{n=0}^2 ((-1)^n / 2^(10n))*(...)| <= C  (10^{-9} -> sharp 5.225775e-11)`). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  let u : ℝ := |Real.pi - (15344967426070242091 : ℝ) / (4884454834805145600 : ℝ)|
  (15344967426070242091 : ℝ) / (4884454834805145600 : ℝ) = (1 / 64 : ℝ) * ((Finset.Icc 0 2).sum (fun n => ((-1 : ℝ) ^ n / ((2 ^ (10 * n) : ℕ) : ℝ)) * (-(32 : ℝ) / ((4 * n + 1 : ℕ) : ℝ) - 1 / ((4 * n + 3 : ℕ) : ℝ) + 256 / ((10 * n + 1 : ℕ) : ℝ) - 64 / ((10 * n + 3 : ℕ) : ℝ) - 4 / ((10 * n + 5 : ℕ) : ℝ) - 4 / ((10 * n + 7 : ℕ) : ℝ) + 1 / ((10 * n + 9 : ℕ) : ℝ)))) → u ≤ C

theorem target_bound : target_pred (5225754/100000000000000000) := by
  unfold target_pred
  dsimp
  intro _
  rw [abs_le]
  constructor <;> linarith only [Real.pi_gt_d20,Real.pi_lt_d20]

#print axioms target_bound

end SharpBounds
