import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.w9_new_040_2_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : w9_new_040_2_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w9-new-040-2-bhatia-davis-variance-envelope-10-`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w9-new-040-2-bhatia-davis-variance-envelope-10- (exclude .lake/) -/



open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w9-new-040-2-bhatia-davis-variance-envelope-10-`) feeding `summit-w9-bhatia-davis-variance-envelope-10-21` (Bhatia–Davis All-n Exact Mean-Zero Variance Envelope on Asymmetric Support [−10, 21]):
    Discrete Second-Moment Paley–Zygmund & Centered Variance Identity (Shift μ_0 = 14/2) -/
def w9_new_040_2_spec : Prop :=
  ∀ (n : ℕ) (w x : Fin n → ℝ),
    (∀ i : Fin n, 0 ≤ w i) →
    (∑ i : Fin n, w i) = 1 →
    (∑ i : Fin n, w i * (x i - (∑ j : Fin n, w j * x j)) ^ 2) ≤
      (∑ i : Fin n, w i * (x i - ((14 : ℝ) / (2 : ℝ))) ^ 2)

theorem target_lemma : w9_new_040_2_spec := by
  intro n w x _ hw
  let θ : ℝ := 14 / 2
  let center : ℝ := ∑ i : Fin n, w i * x i
  have hcenter : (∑ i : Fin n, w i * (x i - center)) = 0 := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hw, one_mul]
    exact sub_self center
  have hsum : (∑ i : Fin n, w i * (x i - θ)^2) =
      (∑ i : Fin n, w i * (x i - center)^2) + (center - θ)^2 := by
    calc
      _ = ∑ i : Fin n, (w i * (x i-center)^2 +
          (2*(center-θ)) * (w i*(x i-center)) + w i*(center-θ)^2) := by
        apply Finset.sum_congr rfl
        intro i _
        ring
      _ = _ := by
        simp only [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.sum_mul,hcenter,hw,one_mul,mul_zero,add_zero]
  change (∑ i : Fin n, w i * (x i - center)^2) ≤ (∑ i : Fin n, w i * (x i - θ)^2)
  rw [hsum]
  exact le_add_of_nonneg_right (sq_nonneg _)

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
