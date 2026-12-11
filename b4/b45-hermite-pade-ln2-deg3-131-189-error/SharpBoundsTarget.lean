/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/he/b45-hermite-pade-ln2-deg3-131-189-error/ (exclude .lake/) -/

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

namespace SharpBounds

/-- Diagonal [3/3] Gauss–Legendre Padé Error |log 2 − 131 / 189| ≤ C (≈ 2.54874 × 10⁻⁵) (`|log 2 - 131 / 189| <= C  (1/10000 -> sharp 2.548744e-5)`). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  let u : ℝ := |Real.log 2 - (131 : ℝ) / 189|
  (∑ j ∈ Finset.range 10, (1 : ℕ)) = 10 ∧
  (u ≤ C)

theorem target_bound : target_pred (254876 / 10000000000) := by
  constructor
  · norm_num
  · change |Real.log 2 - 131 / 189| ≤ (254876 / 10000000000 : ℝ)
    calc
      _ ≤ |Real.log 2 - (287209 / 414355 : ℝ)| + |(287209 / 414355 : ℝ) - (131 / 189 : ℝ)| := by
        simpa only [sub_add_sub_cancel] using
          abs_add_le (Real.log 2 - (287209 / 414355 : ℝ)) ((287209 / 414355 : ℝ) - (131 / 189 : ℝ))
      _ ≤ _ := by
        have h := Real.log_two_near_10
        have h' : (1 / 10 ^ 10 : ℝ) + |(287209 / 414355 : ℝ) - (131 / 189 : ℝ)| ≤ (254876 / 10000000000 : ℝ) := by norm_num
        linarith only [h, h']

#print axioms target_bound

end SharpBounds
