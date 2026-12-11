/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/en/b63-entropy-simplex-max-n3/ (exclude .lake/) -/

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp

namespace SharpBounds

/-- Maximum Shannon entropy on the 3-simplex: `-(p1*log p1 + p2*log p2 + p3*log p3) ≤ C * log 3` (`C = 1`). -/
def target_pred (C : ℝ) : Prop :=
  0 < C ∧ ∀ p1 p2 p3 : ℝ, 0 < p1 → 0 < p2 → 0 < p3 → p1 + p2 + p3 = 1 →
    -(p1 * Real.log p1 + p2 * Real.log p2 + p3 * Real.log p3) ≤ C * Real.log 3

theorem target_bound : target_pred (1) := by
  refine ⟨by norm_num, ?_⟩
  intro p1 p2 p3 h1 h2 h3 hsum
  have h (p : ℝ) (hp : 0 < p) : p * (Real.log (1/3) - Real.log p) ≤ 1/3 - p := by
    have ht := Real.log_le_sub_one_of_pos (div_pos (by norm_num : (0 : ℝ) < 1/3) hp)
    rw [Real.log_div (by norm_num) hp.ne'] at ht
    have hl := mul_le_mul_of_nonneg_left ht hp.le
    have he : p * ((1/3)/p) = 1/3 := by field_simp
    nlinarith only [hl,he]
  rw [one_mul]
  have ht : p1 * (Real.log (1/3) - Real.log p1) +
      p2 * (Real.log (1/3) - Real.log p2) +
      p3 * (Real.log (1/3) - Real.log p3) ≤ 0 := by linarith only [h p1 h1,h p2 h2,h p3 h3,hsum]
  rw [show (1/3 : ℝ) = (3:ℝ)⁻¹ by norm_num, Real.log_inv] at ht
  have he := congrArg (fun x : ℝ => x * Real.log 3) hsum
  nlinarith only [ht,he]

#print axioms target_bound

end SharpBounds
