/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/pa/b40-pade-exp1-deg4-2721-1001-error/ (exclude .lake/) -/

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

namespace SharpBounds

/-- Diagonal (4, 4) Hermite–Padé Approximation Error |e − 2721/1001| ≤ C (`|exp(1) - 2721 / 1001| <= C  (1/1000000 = 1e-6 -> sharp 1.10177e-7)`). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  let u : ℝ := 1
  (∑ j ∈ Finset.range 22, (1 : ℕ)) = 22 ∧
  (|Real.exp u - (2721 : ℝ) / 1001| ≤ C)

theorem target_bound : target_pred (110177327 / 1000000000000000) := by
  constructor
  · norm_num
  · change |Real.exp 1 - 2721 / 1001| ≤ (110177327 / 1000000000000000 : ℝ)
    calc
      _ ≤ |Real.exp 1 - (363916618873 / 133877442384 : ℝ)| + |(363916618873 / 133877442384 : ℝ) - (2721 / 1001 : ℝ)| := by
        simpa only [sub_add_sub_cancel] using
          abs_add_le (Real.exp 1 - (363916618873 / 133877442384 : ℝ)) ((363916618873 / 133877442384 : ℝ) - (2721 / 1001 : ℝ))
      _ ≤ _ := by
        have h := Real.exp_one_near_20
        have h' : (1 / 10 ^ 20 : ℝ) + |(363916618873 / 133877442384 : ℝ) - (2721 / 1001 : ℝ)| ≤ (110177327 / 1000000000000000 : ℝ) := by norm_num
        linarith only [h, h']

#print axioms target_bound

end SharpBounds
