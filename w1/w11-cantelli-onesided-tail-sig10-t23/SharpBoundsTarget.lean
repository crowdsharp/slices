import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under w1/w11-cantelli-onesided-tail-sig10-t23/ (exclude .lake/) -/


open scoped Classical

namespace SharpBounds

/-- Locked CrowdSharp Wave 11 Constant Specification (`w11-cantelli-onesided-tail-sig10-t23` — Probability & Concentration · Cantelli Tail Bounds):
    Cantelli One-Sided Tail Probability Constant for Variance σ² = 100, Threshold t = 23.
    F. P. Cantelli's (1910) exact one-sided tail probability ceiling σ²/(σ²+t²) = 100/629 for mean-zero variance-≤100 random variables at t = 23, strictly beating two-sided Chebyshev σ²/t² = 100/529. -/
noncomputable def target_pred (C : ℝ) : Prop :=
  0 < C ∧ ∀ (n : ℕ) (w x : Fin n → ℝ),
    (∀ i : Fin n, 0 ≤ w i) →
    (∑ i : Fin n, w i) = 1 →
    (∑ i : Fin n, w i * x i) = 0 →
    (∑ i : Fin n, w i * (x i) ^ 2) ≤ (100 : ℝ) →
    (∑ i ∈ Finset.univ.filter (fun i : Fin n => (23 : ℝ) ≤ x i), w i) ≤ C

private theorem shiftedMoment {n : ℕ} (w x : Fin n → ℝ) (a : ℝ) :
    (∑ i, w i * (x i - a)^2) =
      (∑ i, w i * (x i)^2) - (2*a)*(∑ i, w i*x i) + a^2*(∑ i, w i) := by
  calc
    _ = ∑ i, (w i*(x i)^2 - (2*a)*(w i*x i) + a^2*w i) := by
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ = _ := by simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum]

theorem target_bound : target_pred (100/629) := by
  refine ⟨by norm_num, ?_⟩
  intro n w x hw hmass hmean hvar
  let S := Finset.univ.filter (fun i : Fin n => (23 : ℝ) ≤ x i)
  have htail : (395641/529 : ℝ) * (∑ i ∈ S, w i) ≤
      ∑ i ∈ S, w i * (x i + (100/23 : ℝ))^2 := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i hi
    have ht : (23 : ℝ) ≤ x i := (Finset.mem_filter.mp hi).2
    have hnonneg : (0 : ℝ) ≤ (23 : ℝ) + (100/23 : ℝ) := by norm_num
    have hlo : (23 : ℝ) + (100/23 : ℝ) ≤ x i + (100/23 : ℝ) := by linarith only [ht]
    have hb : (395641/529 : ℝ) ≤ (x i + (100/23 : ℝ))^2 := by
      calc
        _ = ((23 : ℝ) + (100/23 : ℝ))^2 := by norm_num
        _ ≤ _ := pow_le_pow_left₀ hnonneg hlo 2
    rw [mul_comm (395641/529 : ℝ) (w i)]
    exact mul_le_mul_of_nonneg_left hb (hw i)
  have hall : (∑ i ∈ S, w i * (x i + (100/23 : ℝ))^2) ≤
      ∑ i : Fin n, w i * (x i + (100/23 : ℝ))^2 :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun i _ _ => mul_nonneg (hw i) (sq_nonneg _))
  have hm := shiftedMoment w x (-(100/23 : ℝ))
  simp only [sub_neg_eq_add, hmass, hmean, mul_one, mul_zero, sub_zero, neg_sq] at hm
  rw [hm] at hall
  change (∑ i ∈ S, w i) ≤ (100/629 : ℝ)
  linarith only [htail,hall,hvar]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
