import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.PaleyZygmundHalfMeanFactorBound (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : PaleyZygmundHalfMeanFactorBound (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/pa/paley-zygmund-half-mean-factor/ (exclude .lake/) -/


open scoped Classical

namespace SharpBounds

/-- Modular Non-Mathlib Component Constant — Paley–Zygmund Half-Mean Anti-Concentration Prefactor (Pr[Z > (1/2) E[Z]] ≥ C · (E[Z])² / E[Z²], C = 1/4) (`paley-zygmund-half-mean-factor`):
    Exact sharp constant C = 1/4 in Pr[Z > (1/2) E[Z]] >= C * E[Z]^2 / E[Z^2]. -/
def PaleyZygmundHalfMeanFactorBound (C : ℝ) : Prop :=
  ∀ (n : ℕ) (p Z : Fin n → ℝ),
    1 ≤ n →
    (∀ i : Fin n, 0 ≤ p i ∧ 0 ≤ Z i) →
    (∑ i : Fin n, p i = 1) →
    0 < (∑ i : Fin n, p i * ((Z i) ^ 2)) →
    let μ := ∑ i : Fin n, p i * Z i
    (C * (μ ^ 2)) / (∑ i : Fin n, p i * ((Z i) ^ 2)) ≤
      (∑ i ∈ Finset.univ.filter (fun i : Fin n => (1 / 2 : ℝ) * μ < Z i), p i)

private theorem restricted_cauchy {n : ℕ} (s : Finset (Fin n)) (p Z : Fin n → ℝ)
    (hp : ∀ i, 0 ≤ p i) :
    (∑ i ∈ s, p i * Z i)^2 ≤ (∑ i ∈ s, p i) * ∑ i : Fin n, p i * (Z i)^2 := by
  have h := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul s
    (r := fun i => p i * Z i) (f := p) (g := fun i => p i * (Z i)^2)
    (fun i _ => hp i) (fun i _ => mul_nonneg (hp i) (sq_nonneg _))
    (fun i _ => le_of_eq (by ring))
  exact h.trans (mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun i _ _ => mul_nonneg (hp i) (sq_nonneg _)))
    (Finset.sum_nonneg (fun i _ => hp i)))

private theorem positive_support_cauchy {n : ℕ} (p Z : Fin n → ℝ) (hp : ∀ i, 0 ≤ p i ∧ 0 ≤ Z i) :
    (∑ i : Fin n, p i * Z i)^2 ≤
      (∑ i ∈ Finset.univ.filter (fun i => 0 < Z i), p i) * ∑ i : Fin n, p i * (Z i)^2 := by
  let s := Finset.univ.filter (fun i => 0 < Z i)
  have he : (∑ i ∈ s, p i * Z i) = ∑ i : Fin n, p i * Z i := by
    apply Finset.sum_subset (Finset.subset_univ _)
    intro i _ his
    have hz : Z i = 0 := le_antisymm (le_of_not_gt (fun hi => his (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩))) (hp i).2
    rw [hz, mul_zero]
  rw [← he]
  exact restricted_cauchy s p Z (fun i => (hp i).1)

theorem target_bound : PaleyZygmundHalfMeanFactorBound (1/4) := by
  intro n p Z _ hp hone hm μ
  classical
  let s := Finset.univ.filter (fun i : Fin n => (1/2 : ℝ)*μ < Z i)
  let t := Finset.univ.filter (fun i : Fin n => ¬ (1/2 : ℝ)*μ < Z i)
  have hμ : 0 ≤ μ := Finset.sum_nonneg (fun i _ => mul_nonneg (hp i).1 (hp i).2)
  have hsplit : (∑ i ∈ s, p i * Z i) + (∑ i ∈ t, p i * Z i) = μ :=
    Finset.sum_filter_add_sum_filter_not Finset.univ _ _
  have ht : (∑ i ∈ t, p i) ≤ 1 := by
    rw [← hone]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun i _ _ => (hp i).1)
  have hlow : (∑ i ∈ t, p i * Z i) ≤ (1 / 2 : ℝ) * μ := by
    calc
      _ ≤ ∑ i ∈ t, (((1/2 : ℝ)*μ) * p i) := by
        apply Finset.sum_le_sum
        intro i hi
        rw [mul_comm (p i)]
        exact mul_le_mul_of_nonneg_right (le_of_not_gt (Finset.mem_filter.mp hi).2) (hp i).1
      _ = ((1/2 : ℝ)*μ) * ∑ i ∈ t, p i := (Finset.mul_sum ..).symm
      _ ≤ _ := by simpa only [mul_one] using mul_le_mul_of_nonneg_left ht (mul_nonneg (by norm_num) hμ)
  have hh : (1 / 2 : ℝ) * μ ≤ ∑ i ∈ s, p i * Z i := by linarith only [hsplit, hlow]
  have hsquare : ((1 / 2 : ℝ) * μ)^2 ≤ (∑ i ∈ s, p i * Z i)^2 :=
    pow_le_pow_left₀ (mul_nonneg (by norm_num) hμ) hh _
  rw [div_le_iff₀ hm]
  change (1 / 4 : ℝ) * μ^2 ≤ _
  rw [show (1 / 4 : ℝ) * μ^2 = ((1 / 2 : ℝ) * μ)^2 by ring]
  exact hsquare.trans (restricted_cauchy s p Z (fun i => (hp i).1))

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
