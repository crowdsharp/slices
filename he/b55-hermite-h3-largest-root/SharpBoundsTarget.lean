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
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under he/b55-hermite-h3-largest-root/ (exclude .lake/) -/


namespace SharpBounds

/-- Airtight Mathlib-bound spec for Largest Root of `He_3`:
    existence of `r > 0` with `r ≤ C` and `r ^ 3 - 3 * r = 0` such that all roots are `≤ r`. -/
def target_pred (C : ℝ) : Prop :=
  ∃ r : ℝ, 0 < r ∧ r ≤ C ∧ (r ^ 3 - 3 * r) = 0 ∧
    ∀ x : ℝ, r < x → (x ^ 3 - 3 * x) ≠ 0

theorem target_bound : target_pred (1732050807569/1000000000000) := by
  let r := Real.sqrt (3 : ℝ)
  have hr : 0 < r := Real.sqrt_pos.2 (by norm_num)
  have hs : r ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  refine ⟨r, hr, ?_, ?_, ?_⟩
  · by_contra! h
    nlinarith [mul_pos (sub_pos.mpr h) (show 0 < r + 1732050807569/1000000000000 by linarith)]
  · rw [show r ^ 3 = r * r ^ 2 by ring, hs]
    ring
  · intro x hx hz
    have hq : 0 < x ^ 2 - 3 := by
      nlinarith [mul_pos (sub_pos.mpr hx) (show 0 < x+r by linarith)]
    have f : x ^ 3 - 3*x = x*(x^2-3) := by ring
    rw [f] at hz
    exact (mul_pos (hr.trans hx) hq).ne' hz

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
