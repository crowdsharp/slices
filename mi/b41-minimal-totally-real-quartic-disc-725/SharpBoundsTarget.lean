/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/mi/b41-minimal-totally-real-quartic-disc-725/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

namespace SharpBounds

/-- Minimal Totally Real Quartic Polynomial Discriminant Δ = 725 ≤ C (x⁴ − x³ − 3x² + x + 1) (`min{disc(x^4 + a*x^3 + b*x^2 + c*x + d) > 0 : 4 distinct real roots in (-2, 3), disc != sq} <= C  (1125 -> 725)`). -/
def target_pred (C : ℝ) : Prop :=
  ∃ a b c d : ℤ, (let f := fun x : ℚ => x ^ 4 + (a : ℚ) * x ^ 3 + (b : ℚ) * x ^ 2 + (c : ℚ) * x + (d : ℚ); 0 < f (-2) ∧ f (-1) < 0 ∧ 0 < f 0 ∧ f (3 / 2) < 0 ∧ 0 < f 3) ∧ (let disc : ℤ := 256 * d ^ 3 - 192 * a * c * d ^ 2 - 128 * b ^ 2 * d ^ 2 + 144 * b * c ^ 2 * d - 27 * c ^ 4 + 144 * a ^ 2 * b * d ^ 2 - 6 * a ^ 2 * c ^ 2 * d - 80 * a * b ^ 2 * c * d + 18 * a * b * c ^ 3 + 16 * b ^ 4 * d - 4 * b ^ 3 * c ^ 2 - 27 * a ^ 4 * d ^ 2 + 18 * a ^ 3 * b * c * d - 4 * a ^ 3 * c ^ 3 - 4 * a ^ 2 * b ^ 3 * d + a ^ 2 * b ^ 2 * c ^ 2; 0 < disc ∧ (∀ m : ℤ, m ^ 2 ≠ disc) ∧ (disc : ℝ) ≤ C)

theorem target_bound : target_pred 725 := by
  refine ⟨-1,-3,1,1,by norm_num,by decide,?_,by norm_num⟩
  intro m hm
  change m^2 = 725 at hm
  have hhi : m ≤ 26 := by
    by_contra! H
    have h := mul_nonneg (show 0 ≤ m-27 by omega) (show 0 ≤ m+27 by omega)
    nlinarith only [h,hm]
  have hlo : -26 ≤ m := by
    by_contra! H
    have h := mul_nonneg (show 0 ≤ -27-m by omega) (show 0 ≤ 27-m by omega)
    nlinarith only [h,hm]
  have h := mul_nonneg (show 0 ≤ 26-m by omega) (show 0 ≤ 26+m by omega)
  nlinarith only [h,hm]

#print axioms target_bound

end SharpBounds
