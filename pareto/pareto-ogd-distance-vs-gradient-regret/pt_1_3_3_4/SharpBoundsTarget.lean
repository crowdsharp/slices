/- CrowdSharp 2D Pareto Frontier Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  theorem target_point : pareto_pred (<x_exact>) (<y_exact>) := ...
   Submit Proof:     POST /api/pareto/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/pareto/pareto-ogd-distance-vs-gradient-regret/ -/

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open scoped Classical

namespace CrowdSharp.Pareto

/-- 2D Pareto Frontier Specification — Online Subgradient Step-Size Dual Trade-Off: Initial-Radius Weight x = 1/(2α) vs. Gradient-Variance Weight y = α/2 (`pareto-ogd-distance-vs-gradient-regret`):
    2D Pareto hyperbola 4xy ≥ 1 trading initial-radius sensitivity against subgradient-norm variance in online convex optimization. -/
noncomputable def pareto_pred (x y : ℝ) : Prop :=
  0 < x ∧ 0 < y ∧
  ∃ α : ℝ, 0 < α ∧
    ∀ (T d : ℕ) (R G : ℝ) (z : Fin (T + 1) → Fin d → ℝ) (g : Fin T → Fin d → ℝ)
      (loss : Fin T → ℝ) (z_star : Fin d → ℝ),
      1 ≤ T → 0 ≤ R → 0 ≤ G →
      (∑ j : Fin d, (z 0 j - z_star j) ^ 2 ≤ R ^ 2) →
      (∀ t : Fin T, ∑ j : Fin d, (g t j) ^ 2 ≤ G ^ 2) →
      (∀ t : Fin T, loss t ≤ ∑ j : Fin d, g t j * (z t.castSucc j - z_star j)) →
      (∀ t : Fin T,
        (∑ j : Fin d, (z t.succ j - z_star j) ^ 2) ≤
        (∑ j : Fin d, (z t.castSucc j - (α / Real.sqrt (T : ℝ)) * g t j - z_star j) ^ 2)) →
      (∑ t : Fin T, loss t) ≤ (x * (R ^ 2) + y * (G ^ 2)) * Real.sqrt (T : ℝ)

private theorem telescope {T d : ℕ} (η : ℝ) (x : Fin (T+1) → Fin d → ℝ)
    (g : Fin T → Fin d → ℝ) (loss : Fin T → ℝ) (u : Fin d → ℝ) (hη : 0 < η)
    (hl : ∀ t : Fin T, loss t ≤ ∑ j : Fin d, g t j * (x t.castSucc j - u j))
    (hp : ∀ t : Fin T, (∑ j : Fin d, (x t.succ j - u j)^2) ≤
      ∑ j : Fin d, (x t.castSucc j - η * g t j - u j)^2) :
    (∑ t : Fin T, loss t) ≤ (∑ j : Fin d, (x 0 j - u j)^2) / (2*η) +
      (η/2)*(∑ t : Fin T, ∑ j : Fin d, (g t j)^2) := by
  let D (t : Fin (T+1)) := ∑ j : Fin d, (x t j - u j)^2
  let V (t : Fin T) := ∑ j : Fin d, (g t j)^2
  have hstep (t : Fin T) : 2*η*loss t ≤ D t.castSucc - D t.succ + η^2*(V t) := by
    have he : (∑ j : Fin d, (x t.castSucc j - η * g t j - u j)^2) =
        D t.castSucc - (2*η)*(∑ j : Fin d, g t j*(x t.castSucc j - u j)) + η^2*(V t) := by
      simp only [D,V,Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j hj
      ring
    have h := hp t
    rw [he] at h
    change D t.succ ≤ _ at h
    have hh := mul_le_mul_of_nonneg_left (hl t) (by positivity : 0 ≤ 2*η)
    linarith only [h, hh]
  have ht : (∑ t : Fin T, (D t.castSucc - D t.succ)) = D 0 - D (Fin.last T) := by
    rw [Finset.sum_sub_distrib]
    have h₁ := Fin.sum_univ_castSucc D
    have h₂ := Fin.sum_univ_succ D
    linarith only [h₁, h₂]
  have hs := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin T))) (fun t _ => hstep t)
  rw [← Finset.mul_sum, Finset.sum_add_distrib, ht, ← Finset.mul_sum] at hs
  have hlast : 0 ≤ D (Fin.last T) := Finset.sum_nonneg (fun j _ => sq_nonneg _)
  change (∑ t : Fin T, loss t) ≤ D 0 / (2*η) + (η/2)*(∑ t : Fin T, V t)
  apply le_of_mul_le_mul_right _ (show 0 < 2*η by positivity)
  calc
    _ = 2*η*(∑ t : Fin T, loss t) := by ring
    _ ≤ D 0 + η^2*(∑ t : Fin T, V t) := by linarith only [hs, hlast]
    _ = _ := by field_simp <;> ring

theorem target_point : pareto_pred (1/3) (3/4) := by
  refine ⟨by norm_num, by norm_num, 3/2, by norm_num, ?_⟩
  intro T d R G x g loss u hT _ _ hD hV hl hp
  let t := Real.sqrt (T : ℝ)
  let η := (3/2 : ℝ) / t
  have ht : 0 < t := Real.sqrt_pos.2 (by exact_mod_cast (show 0 < T by omega))
  have ht2 : t^2 = (T : ℝ) := Real.sq_sqrt (Nat.cast_nonneg _)
  have hη : 0 < η := div_pos (by norm_num) ht
  have hv : (∑ t : Fin T, ∑ j : Fin d, (g t j)^2) ≤ (T : ℝ)*G^2 := by
    calc
      _ ≤ ∑ _t : Fin T, G^2 := Finset.sum_le_sum (fun t _ => hV t)
      _ = _ := by simp [nsmul_eq_mul]
  have hb := telescope η x g loss u hη hl hp
  change (∑ r : Fin T, loss r) ≤ (1/3*R^2 + 3/4*G^2)*t
  calc
    _ ≤ _ := hb
    _ ≤ R^2/(2*η) + (η/2)*((T : ℝ)*G^2) :=
      add_le_add (div_le_div_of_nonneg_right hD (by positivity))
        (mul_le_mul_of_nonneg_left hv (by positivity))
    _ = _ := by
      rw [← ht2]
      dsimp [η]
      field_simp [ht.ne']
      <;> ring

#print axioms target_point

end CrowdSharp.Pareto
