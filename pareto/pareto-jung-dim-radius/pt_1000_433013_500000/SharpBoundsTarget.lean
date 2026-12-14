import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace CrowdSharp.Pareto

open Finset

/-- 2D Pareto Frontier Specification: Jung Circumradius Frontier: Dimension d vs. Exact Covering Radius √(d/(2d+2)) -/
noncomputable def pareto_pred (x y : ℝ) : Prop :=
  2 ≤ x ∧ 0 < y ∧ ∃ (d : ℕ), 2 ≤ d ∧ x ≤ (d : ℝ) ∧ ∀ (m : ℕ) (P : Fin m → Fin d → ℝ), 1 ≤ m → (∀ i j, (∑ k, (P i k - P j k) ^ 2) ≤ 1) → ∃ c : Fin d → ℝ, ∀ i, (∑ k, (P i k - c k) ^ 2) ≤ y ^ 2

/-- The midpoint of a diametral pair covers a finite set with squared radius at most 3/4. -/
theorem squared_radius_of_diameter_pair {m d : ℕ} (hm : 1 ≤ m) (P : Fin m → Fin d → ℝ)
    (hdiam : ∀ i j, (∑ k, (P i k - P j k) ^ 2) ≤ 1) :
    ∃ c : Fin d → ℝ, ∀ i, (∑ k, (P i k - c k) ^ 2) ≤ 3 / 4 := by
  let i₀ : Fin m := ⟨0, hm⟩
  let dsq (ij : Fin m × Fin m) : ℝ := ∑ k, (P ij.1 k - P ij.2 k) ^ 2
  obtain ⟨p, _, hp⟩ := exists_max_image (univ : Finset (Fin m × Fin m)) dsq
    ⟨(i₀, i₀), mem_univ _⟩
  refine ⟨fun k => (P p.1 k + P p.2 k) / 2, fun i => ?_⟩
  have hmid : (∑ k, (P i k - (P p.1 k + P p.2 k) / 2) ^ 2) =
      dsq (i, p.1) / 2 + dsq (i, p.2) / 2 - dsq p / 4 := by
    calc
      _ = ∑ k, ((1 / 2 : ℝ) * (P i k - P p.1 k) ^ 2 +
          (1 / 2 : ℝ) * (P i k - P p.2 k) ^ 2 - (1 / 4 : ℝ) * (P p.1 k - P p.2 k) ^ 2) := by
        exact sum_congr rfl (fun k _ => by ring)
      _ = _ := by
        simp only [sum_sub_distrib, sum_add_distrib, ← mul_sum, dsq]
        ring
  rw [hmid]
  exact le_trans (by linarith only [hp (i, p.1) (mem_univ _), hp (i, p.2) (mem_univ _)])
    (show (3 / 4 : ℝ) * dsq p ≤ 3 / 4 by linarith only [hdiam p.1 p.2])

theorem target_point : pareto_pred 1000 (433013 / 500000) := by
  refine ⟨by norm_num, by norm_num, 1000, by norm_num, by norm_num, ?_⟩
  intro m P hm hdiam
  obtain ⟨c, hc⟩ := squared_radius_of_diameter_pair hm P hdiam
  exact ⟨c, fun i => (hc i).trans (by norm_num)⟩

#print axioms target_point

end CrowdSharp.Pareto
