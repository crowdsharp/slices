/- CrowdSharp Grand Problem Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    SharpBounds.target_conjecture : Prop (DO NOT MODIFY)
   Required Export:  theorem target_theorem : target_conjecture := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/summits/submit (JSON `summit_id`: `summit-w10-diaz-metcalf-complementary-slope-1-10`, single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under summits/summit-w10-diaz-metcalf-complementary-slope-1-10/ (exclude .lake/) -/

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

/-- Classical ∀n Capstone Summit (`summit-w10-diaz-metcalf-complementary-slope-1-10`, `S-1899`):
    Diaz–Metcalf All-n Complementary Bilinear Slope Inequality on Cone [1, 10].
    Proves Diaz & Metcalf's (1963) dimension-free complementary Cauchy–Schwarz inequality ∑ v_i² + 10 ∑ u_i² ≤ 11 ∑ u_i v_i across all n ∈ ℕ when u_i ≤ v_i ≤ 10 u_i.
    Submit via `POST /api/summits/submit` or PR to `https://github.com/crowdsharp/slices` under `summits/summit-w10-diaz-metcalf-complementary-slope-1-10/`. -/
def target_conjecture : Prop :=
  ∀ (n : ℕ) (u v : Fin n → ℝ),
    (∀ i : Fin n, 0 ≤ u i ∧ u i ≤ v i ∧ v i ≤ (10 : ℝ) * u i) →
    (∑ i : Fin n, (v i) ^ 2) + (10 : ℝ) * (∑ i : Fin n, (u i) ^ 2) ≤ (11 : ℝ) * (∑ i : Fin n, u i * v i)

theorem target_theorem : target_conjecture := by
  intro n u v h
  have hh := complementary_slopes u v 1 10
    (fun i => by simpa only [one_mul] using (h i).2)
  norm_num at hh ⊢
  exact hh

end SharpBounds

#print axioms SharpBounds.target_theorem
