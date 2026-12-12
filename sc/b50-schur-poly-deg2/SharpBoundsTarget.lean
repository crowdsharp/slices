import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under sc/b50-schur-poly-deg2/ (exclude .lake/) -/


namespace SharpBounds

/-- Airtight Mathlib-bound spec for Schur's Polynomial Inequality (degree 2):
    if `|a x^2 + b x| ≤ M` on `[-1, 1]`, then `|a x + b| ≤ C · M` on `[-1, 1]` (sharp `C = 2`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ (a b M : ℝ),
    0 ≤ M →
    (∀ x : ℝ, -1 ≤ x → x ≤ 1 → |a * x ^ 2 + b * x| ≤ M) →
    ∀ x : ℝ, -1 ≤ x → x ≤ 1 → |a * x + b| ≤ C * M

theorem target_bound : target_pred (1) := by
  intro a b M _ hb x hx₁ hx₂
  have hright : |a + b| ≤ M := by simpa only [one_pow, mul_one] using hb 1 (by norm_num) (by norm_num)
  have hleft : |b - a| ≤ M := by
    have h := hb (-1) (le_refl _) (by norm_num)
    have he : a * (-1 : ℝ)^2 + b*(-1) = -(b-a) := by ring
    simpa only [he, abs_neg] using h
  have hu : 0 ≤ (1+x)/2 := by linarith
  have hv : 0 ≤ (1-x)/2 := by linarith
  have he : a*x+b = ((1+x)/2)*(a+b) + ((1-x)/2)*(b-a) := by ring
  rw [one_mul, he]
  calc
    _ ≤ |((1+x)/2)*(a+b)| + |((1-x)/2)*(b-a)| := abs_add_le _ _
    _ ≤ ((1+x)/2)*M + ((1-x)/2)*M := by
      rw [abs_mul, abs_mul, abs_of_nonneg hu, abs_of_nonneg hv]
      exact add_le_add (mul_le_mul_of_nonneg_left hright hu) (mul_le_mul_of_nonneg_left hleft hv)
    _ = M := by ring

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
