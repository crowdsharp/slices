/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under hi/b68-hilbert-double-series-2x2/ (exclude .lake/) -/

import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace CrowdSharpHilbert
private theorem cs_two (a b c d : ℝ) :
    a * c + b * d ≤ Real.sqrt (a ^ 2 + b ^ 2) * Real.sqrt (c ^ 2 + d ^ 2) := by
  rw [← Real.sqrt_mul (add_nonneg (sq_nonneg _) (sq_nonneg _))]
  apply Real.le_sqrt_of_sq_le
  nlinarith only [sq_nonneg (a * d - b * c)]
end CrowdSharpHilbert

namespace SharpBounds

/-- 2×2 Hilbert bilinear form bound: `a0*b0 + (a0*b1 + a1*b0)/2 + a1*b1/3 ≤ C * √(a0^2+a1^2) * √(b0^2+b1^2)` (`C = π`). -/
def target_pred (C : ℝ) : Prop :=
  0 < C ∧ ∀ a0 a1 b0 b1 : ℝ,
    a0 * b0 + (a0 * b1 + a1 * b0) / 2 + a1 * b1 / 3 ≤
      C * Real.sqrt (a0 ^ 2 + a1 ^ 2) * Real.sqrt (b0 ^ 2 + b1 ^ 2)

theorem target_bound : target_pred (1.2675918792439982155199) := by
  refine ⟨by norm_num, ?_⟩
  intro a₀ a₁ b₀ b₁
  let C : ℝ := 1.2675918792439982155199
  let u := b₀ + b₁ / 2
  let v := b₀ / 2 + b₁ / 3
  have hC : 0 ≤ C := by norm_num [C]
  have hnorm : u ^ 2 + v ^ 2 ≤ C ^ 2 * (b₀ ^ 2 + b₁ ^ 2) := by
    let d : ℝ := C ^ 2 - 5 / 4
    have hd : 0 < d := by norm_num [d, C]
    have hdet : 0 ≤ d * (C ^ 2 - 13 / 36) - (2 / 3) ^ 2 := by norm_num [d, C]
    rw [← sub_nonneg]
    apply nonneg_of_mul_nonneg_left _ hd
    have hsum : 0 ≤ (d * b₀ - (2 / 3) * b₁) ^ 2 +
        (d * (C ^ 2 - 13 / 36) - (2 / 3) ^ 2) * b₁ ^ 2 :=
      add_nonneg (sq_nonneg _) (mul_nonneg hdet (sq_nonneg _))
    calc
      _ = (d * b₀ - (2 / 3) * b₁) ^ 2 +
          (d * (C ^ 2 - 13 / 36) - (2 / 3) ^ 2) * b₁ ^ 2 := by dsimp [d, u, v]; ring
      _ ≥ 0 := hsum
  have hs : Real.sqrt (u ^ 2 + v ^ 2) ≤ C * Real.sqrt (b₀ ^ 2 + b₁ ^ 2) := by
    calc
      _ ≤ Real.sqrt (C ^ 2 * (b₀ ^ 2 + b₁ ^ 2)) := Real.sqrt_le_sqrt hnorm
      _ = _ := by rw [Real.sqrt_mul (sq_nonneg C), Real.sqrt_sq hC]
  have hCS := CrowdSharpHilbert.cs_two a₀ a₁ u v
  calc
    _ = a₀ * u + a₁ * v := by dsimp [u, v]; ring
    _ ≤ Real.sqrt (a₀ ^ 2 + a₁ ^ 2) * Real.sqrt (u ^ 2 + v ^ 2) := hCS
    _ ≤ Real.sqrt (a₀ ^ 2 + a₁ ^ 2) * (C * Real.sqrt (b₀ ^ 2 + b₁ ^ 2)) :=
      mul_le_mul_of_nonneg_left hs (Real.sqrt_nonneg _)
    _ = _ := by dsimp [C]; ring

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
