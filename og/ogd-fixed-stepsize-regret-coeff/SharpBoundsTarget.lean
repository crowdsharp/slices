/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.OgdFixedStepsizeRegretCoeffBound (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : OgdFixedStepsizeRegretCoeffBound (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/og/ogd-fixed-stepsize-regret-coeff/ (exclude .lake/) -/

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases

open scoped Classical

namespace SharpBounds

/-- Modular Non-Mathlib Component Constant — Zinkevich Online Projected Subgradient Regret Constant (∑ loss_t ≤ C · R · G · √T) (`ogd-fixed-stepsize-regret-coeff`):
    Exact sharp constant C = 1 in Zinkevich's R G √T projected online subgradient descent regret bound. -/
def OgdFixedStepsizeRegretCoeffBound (C : ℝ) : Prop :=
  ∀ (T d : ℕ) (R G : ℝ) (x : Fin (T + 1) → Fin d → ℝ) (g : Fin T → Fin d → ℝ)
    (loss : Fin T → ℝ) (x_star : Fin d → ℝ),
    1 ≤ T → 0 < R → 0 < G →
    (∑ j : Fin d, (x 0 j - x_star j) ^ 2 ≤ R ^ 2) →
    (∀ t : Fin T, ∑ j : Fin d, (g t j) ^ 2 ≤ G ^ 2) →
    (∀ t : Fin T, loss t ≤ ∑ j : Fin d, g t j * (x t.castSucc j - x_star j)) →
    (∀ t : Fin T,
      (∑ j : Fin d, (x t.succ j - x_star j) ^ 2) ≤
      (∑ j : Fin d, (x t.castSucc j - (R / (G * Real.sqrt (T : ℝ))) * g t j - x_star j) ^ 2)) →
    (∑ t : Fin T, loss t) ≤ C * R * G * Real.sqrt (T : ℝ)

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

theorem target_bound : OgdFixedStepsizeRegretCoeffBound 1 := by
  intro T d R G x g loss u hT hR hG hD hV hl hp
  let t := Real.sqrt (T : ℝ)
  let η := R / (G*t)
  have ht : 0 < t := Real.sqrt_pos.2 (by exact_mod_cast (show 0 < T by omega))
  have ht2 : t^2 = (T : ℝ) := Real.sq_sqrt (Nat.cast_nonneg _)
  have hη : 0 < η := div_pos hR (mul_pos hG ht)
  have hv : (∑ t : Fin T, ∑ j : Fin d, (g t j)^2) ≤ (T : ℝ)*G^2 := by
    calc
      _ ≤ ∑ _t : Fin T, G^2 := Finset.sum_le_sum (fun t _ => hV t)
      _ = _ := by simp [nsmul_eq_mul]
  have hb := telescope η x g loss u hη hl hp
  change (∑ r : Fin T, loss r) ≤ 1*R*G*t
  calc
    _ ≤ _ := hb
    _ ≤ R^2/(2*η) + (η/2)*((T : ℝ)*G^2) :=
      add_le_add (div_le_div_of_nonneg_right hD (by positivity))
        (mul_le_mul_of_nonneg_left hv (by positivity))
    _ = _ := by
      rw [← ht2]
      dsimp [η]
      field_simp [hR.ne', hG.ne', ht.ne']
      <;> ring

theorem coefficient_floor (C : ℝ) (h : OgdFixedStepsizeRegretCoeffBound C) : 1 ≤ C := by
  let x : Fin 2 → Fin 1 → ℝ := fun t _ => if t = 0 then 1 else 0
  have hh := h 1 1 1 1 x (fun _ _ => 1) (fun _ => 1) (fun _ => 0) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num [x]) (by intro t; norm_num)
    (by intro t; fin_cases t; norm_num [x])
    (by intro t; fin_cases t; norm_num [x])
  norm_num at hh
  exact hh

#print axioms coefficient_floor

#print axioms target_bound

end SharpBounds
