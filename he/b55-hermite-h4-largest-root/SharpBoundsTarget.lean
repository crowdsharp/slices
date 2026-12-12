import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under he/b55-hermite-h4-largest-root/ (exclude .lake/) -/


namespace SharpBounds

/-- Airtight Mathlib-bound spec for Largest Root of `He_4`:
    existence of `r > 0` with `r ≤ C` and `r ^ 4 - 6 * r ^ 2 + 3 = 0` such that all roots are `≤ r`. -/
def target_pred (C : ℝ) : Prop :=
  ∃ r : ℝ, 0 < r ∧ r ≤ C ∧ (r ^ 4 - 6 * r ^ 2 + 3) = 0 ∧
    ∀ x : ℝ, r < x → (x ^ 4 - 6 * x ^ 2 + 3) ≠ 0

theorem target_bound : target_pred (2334414218339/1000000000000) := by
  let t := Real.sqrt (6 : ℝ)
  let r := Real.sqrt (3 + t)
  have ht : 0 ≤ t := Real.sqrt_nonneg 6
  have ht2 : t ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  have htop : t ≤ 2449489742784 / 1000000000000 := by
    by_contra! h
    nlinarith [mul_pos (sub_pos.mpr h)
      (show 0 < t + 2449489742784 / 1000000000000 by linarith)]
  have hr : 0 < r := Real.sqrt_pos.2 (by linarith)
  have hr2 : r ^ 2 = 3 + t := Real.sq_sqrt (by linarith)
  have hfactor (x : ℝ) : x^4-6*x^2+3 = (x^2-(3+t))*(x^2-(3-t)) := by
    calc
      _ = (x^2-(3+t))*(x^2-(3-t)) + (t^2-6) := by ring
      _ = _ := by rw [ht2, sub_self, add_zero]
  refine ⟨r, hr, ?_, ?_, ?_⟩
  · by_contra! h
    nlinarith [mul_pos (sub_pos.mpr h)
      (show 0 < r + 2334414218339 / 1000000000000 by linarith)]
  · rw [hfactor, hr2, sub_self, zero_mul]
  · intro x hx hz
    have hq : 0 < x^2-(3+t) := by
      nlinarith [mul_pos (sub_pos.mpr hx) (show 0 < x+r by linarith)]
    rw [hfactor] at hz
    exact (mul_pos hq (show 0 < x^2-(3-t) by linarith)).ne' hz

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
