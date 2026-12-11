import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity.Basic
import Mathlib.Tactic.Ring

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.MirrorDescentL1LinfFenchelCoeffBound (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : MirrorDescentL1LinfFenchelCoeffBound (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/mi/mirror-descent-l1-linf-fenchel-coeff/ (exclude .lake/) -/


open scoped Classical

namespace SharpBounds

/-- Modular Non-Mathlib Component Constant — Mirror-Descent ℓ₁–ℓ_∞ Fenchel–Young Dual Variance Coefficient (⟨g, p − q⟩ − ‖p − q‖₁²/(2η) ≤ C · η G², C = 1/2) (`mirror-descent-l1-linf-fenchel-coeff`):
    Exact sharp dual variance constant C = 1/2 in 1-strongly-convex l_1 Mirror Descent. -/
def MirrorDescentL1LinfFenchelCoeffBound (C : ℝ) : Prop :=
  ∀ (d : ℕ) (g p q : Fin d → ℝ) (G η : ℝ),
    1 ≤ d → 0 < G → 0 < η → (∀ i : Fin d, |g i| ≤ G) →
    (∑ i : Fin d, g i * (p i - q i)) - ((1 / (2 * η)) * ((∑ i : Fin d, |p i - q i|) ^ 2)) ≤
      C * η * (G ^ 2)

private theorem fenchel_bound (d : ℕ) (g p q : Fin d → ℝ) (G η : ℝ) (hη : 0 < η)
    (hG : ∀ i : Fin d, |g i| ≤ G) :
    (∑ i : Fin d, g i * (p i - q i)) - ((1 / (2 * η)) * ((∑ i : Fin d, |p i - q i|) ^ 2)) ≤
      (η / 2) * G ^ 2 := by
  let r := ∑ i : Fin d, |p i - q i|
  have hsum : (∑ i : Fin d, g i * (p i - q i)) ≤ G * r := by
    simp only [r, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    exact (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hG i) (abs_nonneg _))
  calc
    _ ≤ G * r - (1 / (2 * η)) * r^2 := sub_le_sub_right hsum _
    _ = (η / 2) * G^2 - (r - η * G)^2 / (2 * η) := by
      field_simp
      ring
    _ ≤ _ := sub_le_self _ (div_nonneg (sq_nonneg _) (by positivity))

theorem target_bound : MirrorDescentL1LinfFenchelCoeffBound (1/2) := by
  intro d g p q G η _ _ hη hG
  convert fenchel_bound d g p q G η hη hG using 1
  ring

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
