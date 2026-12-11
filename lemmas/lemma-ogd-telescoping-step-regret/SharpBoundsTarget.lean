/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lemmas/spec_lemma_ogd_telescoping_step_regret/ -/

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Online Projected Subgradient Telescoping Potential Regret Bound (`lemma-ogd-telescoping-step-regret`): Telescopes squared Euclidean distance ‖x_t − x_*‖₂² across T projected subgradient steps for any constant step size η > 0. -/
def lemma_ogd_telescoping_step_regret_spec : Prop :=
  ∀ (T d : ℕ) (eta : ℝ) (x : Fin (T + 1) → Fin d → ℝ) (g : Fin T → Fin d → ℝ)
    (loss : Fin T → ℝ) (x_star : Fin d → ℝ),
    0 < eta →
    (∀ t : Fin T, loss t ≤ ∑ j : Fin d, g t j * (x t.castSucc j - x_star j)) →
    (∀ t : Fin T,
      (∑ j : Fin d, (x t.succ j - x_star j) ^ 2) ≤
      (∑ j : Fin d, (x t.castSucc j - eta * g t j - x_star j) ^ 2)) →
    (∑ t : Fin T, loss t) ≤
      (∑ j : Fin d, (x 0 j - x_star j) ^ 2) / (2 * eta) +
      (eta / 2) * (∑ t : Fin T, ∑ j : Fin d, (g t j) ^ 2)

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

theorem target_lemma : lemma_ogd_telescoping_step_regret_spec := by
  intro T d η x g loss u hη hl hp
  exact telescope η x g loss u hη hl hp

#print axioms target_lemma

end CrowdSharp.Lemmas
