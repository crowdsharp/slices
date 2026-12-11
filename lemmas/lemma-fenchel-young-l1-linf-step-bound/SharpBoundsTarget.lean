import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity.Basic
import Mathlib.Tactic.Ring

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lemmas/spec_lemma_fenchel_young_l1_linf_step_bound/ -/



open scoped Classical

namespace CrowdSharp.Lemmas

/-- Mirror-Descent ℓ₁–ℓ_∞ Fenchel–Young Step Inequality (⟨g, p − q⟩ − (1/(2η)) ‖p − q‖₁² ≤ (η/2) G²) (`lemma-fenchel-young-l1-linf-step-bound`): Combines Hölder's inequality ∑ g_i (p_i − q_i) ≤ G ‖p − q‖₁ with completing the square G r − r²/(2η) = (η/2)G² − (r − ηG)²/(2η) ≤ (η/2)G²! -/
def lemma_fenchel_young_l1_linf_step_bound_spec : Prop :=
  ∀ (d : ℕ) (g p q : Fin d → ℝ) (G η : ℝ),
    0 ≤ G → 0 < η → (∀ i : Fin d, |g i| ≤ G) →
    (∑ i : Fin d, g i * (p i - q i)) - ((1 / (2 * η)) * ((∑ i : Fin d, |p i - q i|) ^ 2)) ≤
      (η / 2) * (G ^ 2)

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

theorem target_lemma : lemma_fenchel_young_l1_linf_step_bound_spec := by
  intro d g p q G η _ hη hG
  exact fenchel_bound d g p q G η hη hG

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
