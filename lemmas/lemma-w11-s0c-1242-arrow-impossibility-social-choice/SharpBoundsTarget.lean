/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.w11_s0c_1242_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : w11_s0c_1242_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w11-s0c-1242-arrow-impossibility-social-choice`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w11-s0c-1242-arrow-impossibility-social-choice/ (exclude .lake/) -/

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.NormNum

/-!
  CrowdSharp Wildcard Donor `affine-weight-finite-cauchy` (verified_donor, reused 3x)
  Summary: Weighted Cauchy with positive or affine denominators on arbitrary finite sets
  Origin : lemma `lemma-w9-s0-0015-dirichlet-divisor` by @albenweeks
-/
/- @donor: affine-weight-finite-cauchy | Weighted Cauchy with positive or affine denominators on arbitrary finite sets -/
section CrowdSharpDonor

theorem crowdsharp_weighted_cauchy_pos {ι : Type*}
    (s : Finset ι) (d x : ι → ℝ) (hd : ∀ i ∈ s, 0 < d i) :
    (∑ i ∈ s, x i) ^ 2 ≤
      (∑ i ∈ s, (x i) ^ 2 / d i) * (∑ i ∈ s, d i) := by
  apply Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul s
  · intro i hi
    exact div_nonneg (sq_nonneg _) (hd i hi).le
  · intro i hi
    exact (hd i hi).le
  · intro i hi
    rw [div_mul_cancel₀ _ (hd i hi).ne']

theorem crowdsharp_weighted_cauchy_affine {ι : Type*}
    (s : Finset ι) (w x : ι → ℝ) (a b : ℝ)
    (ha : 0 ≤ a) (hb : 0 < b) (hw : ∀ i ∈ s, 0 ≤ w i) :
    (∑ i ∈ s, x i) ^ 2 ≤
      (∑ i ∈ s, (x i) ^ 2 / (a * w i + b)) * (∑ i ∈ s, (a * w i + b)) := by
  apply crowdsharp_weighted_cauchy_pos
  intro i hi
  exact add_pos_of_nonneg_of_pos (mul_nonneg ha (hw i hi)) hb

example :
    (∑ i : Fin 1, (2 : ℝ)) ^ 2 ≤
      (∑ i : Fin 1, (2 : ℝ) ^ 2 / (3 * 1 + 4)) * (∑ i : Fin 1, (3 * 1 + 4 : ℝ)) := by
  exact crowdsharp_weighted_cauchy_affine Finset.univ (fun _ : Fin 1 => 1)
    (fun _ => 2) 3 4 (by norm_num) (by norm_num) (by intros; norm_num)

end CrowdSharpDonor
/- @end_donor -/



private theorem two_bin_cauchy (x y a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    (x+y)^2/(a+b) ≤ x^2/a + y^2/b := by
  let d : Fin 2 → ℝ := fun i => if i = 0 then a else b
  let f : Fin 2 → ℝ := fun i => if i = 0 then x else y
  have hd (i : Fin 2) (_ : i ∈ Finset.univ) : 0 < d i := by
    simp only [d]
    split <;> assumption
  have h := crowdsharp_weighted_cauchy_pos Finset.univ d f hd
  apply (div_le_iff₀ (add_pos ha hb)).mpr
  simpa [d, f, Fin.sum_univ_two] using h


open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w11-s0c-1242-arrow-impossibility-social-choice`) feeding `summit-arrow-impossibility-social-choice` (Arrow's Impossibility Theorem (Unanimity + IIA ⇒ Dictatorship)):
    Two-Bin Sedrakyan Information-Pooling Convexity Lemma (Weights (39, 30)) -/
def w11_s0c_1242_spec : Prop :=
  ∀ (n : ℕ) (a₁ a₂ b₁ b₂ : Fin n → ℝ),
    (∀ i : Fin n, 0 < b₁ i ∧ 0 < b₂ i) →
    (∑ i : Fin n, ((39 : ℝ) * (a₁ i + a₂ i)) ^ 2 / ((30 : ℝ) * (b₁ i + b₂ i))) ≤
      (∑ i : Fin n, (((39 : ℝ) * a₁ i) ^ 2 / ((30 : ℝ) * b₁ i) + ((39 : ℝ) * a₂ i) ^ 2 / ((30 : ℝ) * b₂ i)))

theorem target_lemma : w11_s0c_1242_spec := by
  intro n a₁ a₂ b₁ b₂ h
  apply Finset.sum_le_sum
  intro i _
  have hp := two_bin_cauchy (39*a₁ i) (39*a₂ i) (30*b₁ i) (30*b₂ i)
    (mul_pos (by norm_num) (h i).1) (mul_pos (by norm_num) (h i).2)
  simpa only [← mul_add] using hp

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
