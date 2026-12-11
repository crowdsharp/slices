/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under w1/w10-diaz-metcalf-slopes-13-22/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/- @donor: diaz-metcalf-complementary-slopes | Quadratic sum bound when corresponding entries lie between two fixed slopes.
-/
private theorem complementary_slopes {n : ℕ} (u v : Fin n → ℝ) (lo hi : ℝ)
    (hx : ∀ i, lo * u i ≤ v i ∧ v i ≤ hi * u i) :
    (∑ i, (v i)^2) + lo*hi*(∑ i, (u i)^2) ≤
      (lo+hi)*(∑ i, u i*v i) := by
  have pointwise (i : Fin n) :
      (v i)^2 + lo*hi*(u i)^2 ≤ (lo+hi)*(u i*v i) := by
    obtain ⟨hlo, hhi⟩ := hx i
    have h := mul_nonneg (sub_nonneg.mpr hlo) (sub_nonneg.mpr hhi)
    nlinarith only [h]
  calc
    _ = ∑ i, ((v i)^2 + lo*hi*(u i)^2) := by
      rw [Finset.sum_add_distrib, Finset.mul_sum]
    _ ≤ ∑ i, (lo+hi)*(u i*v i) := Finset.sum_le_sum fun i _ => pointwise i
    _ = _ := by rw [Finset.mul_sum]

example {n : ℕ} (u v : Fin n → ℝ)
    (h : ∀ i, u i ≤ v i ∧ v i ≤ 2*u i) :
    (∑ i, (v i)^2) + 2*(∑ i, (u i)^2) ≤ 3*(∑ i, u i*v i) := by
  have h' := complementary_slopes u v 1 2 (fun i => by simpa only [one_mul] using h i)
  norm_num at h' ⊢
  exact h'
/- @end_donor -/


open scoped Classical

namespace SharpBounds

/-- Locked CrowdSharp Wave 10 Constant Specification (`w10-diaz-metcalf-slopes-13-22` — Analysis & Inequalities · Diaz–Metcalf Bounds):
    Diaz–Metcalf Complementary Slope Constant on Cone 13 u_i ≤ v_i ≤ 22 u_i.
    Exact Diaz–Metcalf (1963) additive reverse inner-product constant m + M = 35 for 13 u_i ≤ v_i ≤ 22 u_i, strictly below the symmetric upper-slope bound 2M = 44. -/
def target_pred (C : ℝ) : Prop :=
  0 < C ∧ ∀ (n : ℕ) (u v : Fin n → ℝ),
    (∀ i : Fin n, 0 ≤ u i ∧ (13 : ℝ) * u i ≤ v i ∧ v i ≤ (22 : ℝ) * u i) →
    (∑ i : Fin n, (v i) ^ 2) + (286 : ℝ) * (∑ i : Fin n, (u i) ^ 2) ≤ C * (∑ i : Fin n, u i * v i)

theorem target_bound : target_pred (35) := by
  refine ⟨by norm_num, ?_⟩
  intro n u v h
  have hh := complementary_slopes u v 13 22
    (fun i => by simpa only [one_mul] using (h i).2)
  norm_num at hh ⊢
  exact hh

end SharpBounds

#print axioms SharpBounds.target_bound
