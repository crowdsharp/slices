/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.HallSquareCubeRatioUpperEnvelopeBound (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : HallSquareCubeRatioUpperEnvelopeBound (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/ha/hall-square-cube-ratio-upper-envelope/ (exclude .lake/) -/

import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

open scoped Classical

namespace SharpBounds

/-- Open-Problem Frontier Constant — Hall's Square–Cube Normalized Ratio Infimum Upper Envelope (inf_{x³ ≠ y²} |x³ − y²| / √x ≤ C) (`hall-square-cube-ratio-upper-envelope`):
    Smallest certified upper bound C on inf_{x^3 != y^2} |x^3 - y^2| / sqrt(x). -/
def HallSquareCubeRatioUpperEnvelopeBound (C : ℝ) : Prop :=
  0 < C ∧
  ∃ x y : ℕ, 1 ≤ x ∧ x ^ 3 ≠ y ^ 2 ∧
    (Int.natAbs ((x : ℤ) ^ 3 - (y : ℤ) ^ 2) : ℝ) ≤ C * Real.sqrt (x : ℝ)

theorem target_bound : HallSquareCubeRatioUpperEnvelopeBound (21458999824121239827588499907/1000000000000000000000000000000) := by
  refine ⟨by norm_num,5853886516781223,447884928428402042307918,by norm_num,by norm_num,?_⟩
  change (1641843:ℝ) ≤ (21458999824121239827588499907/1000000000000000000000000000000:ℝ)*Real.sqrt 5853886516781223
  apply le_of_pow_le_pow_left₀ (n:=2) (by decide) (by positivity)
  rw [mul_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5853886516781223)]
  norm_num

#print axioms target_bound

end SharpBounds
