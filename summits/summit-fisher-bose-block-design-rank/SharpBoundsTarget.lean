/- CrowdSharp Grand Problem Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    SharpBounds.target_conjecture : Prop (DO NOT MODIFY)
   Required Export:  theorem target_theorem : target_conjecture := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/summits/submit (JSON `summit_id`: `summit-fisher-bose-block-design-rank`, single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under summits/summit-fisher-bose-block-design-rank/ (exclude .lake/) -/

import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open scoped Classical

namespace SharpBounds

/-- Grand Problem Specification — Fisher's Non-Uniform Intersecting Block-Design Inequality (b ≥ v) & Bose Gram-Determinant Theorem (`summit-fisher-bose-block-design-rank`):
    In every non-degenerate pairwise balanced design on v ≥ 2 points and b blocks where every two distinct points co-occur in exactly λ ≥ 1 blocks (and no block contains all v points, or r_i > λ), the v × b incidence matrix M satisfies det(M Mᵀ) > 0, forcing b ≥ v!
    Export required in `SharpBoundsTarget.lean`:
      `theorem target_theorem : target_conjecture := ...`
    using standard Lean 4 axioms only (`--trust=0`, `0 sorry`, `leanprover/lean4:v4.36.0`). 
    Submit via `POST /api/summits/submit` or PR to `https://github.com/crowdsharp/slices` under `summits/summit-fisher-bose-block-design-rank/`. -/
def target_conjecture : Prop :=
  ∀ (v b lam : ℕ) (M : Fin v → Fin b → ℕ),
    2 ≤ v → 1 ≤ lam →
    (∀ i : Fin v, ∀ j : Fin b, M i j = 0 ∨ M i j = 1) →
    (∀ i : Fin v, lam < ∑ j : Fin b, M i j) →
    (∀ i₁ i₂ : Fin v, i₁ ≠ i₂ → ∑ j : Fin b, (M i₁ j) * (M i₂ j) = lam) →
    v ≤ b

theorem target_theorem : target_conjecture := by
  classical
  intro v b lam M _ hLam h01 hsum hpair
  let X (i : Fin v) (j : Fin b) : ℝ := M i j
  let d (i : Fin v) : ℝ := (∑ j, X i j) - lam
  have hd (i : Fin v) : 0 < d i := by
    have h : (lam : ℝ) < (∑ j, X i j) := by
      dsimp only [X]
      exact_mod_cast hsum i
    exact sub_pos.mpr h
  have hgram (i k : Fin v) : (∑ j, X i j * X k j) = (if i = k then d k else 0) + lam := by
    by_cases h : i = k
    · subst i
      have hx (j : Fin b) : X k j * X k j = X k j := by
        rcases h01 k j with hh | hh <;> simp [X,hh]
      simp only [if_true, hx, d, sub_add_cancel]
    · simp only [h, if_false, zero_add]
      dsimp only [X]
      exact_mod_cast hpair i k h
  have hlin : LinearIndependent ℝ X := by
    apply Fintype.linearIndependent_iff.mpr
    intro c hc i
    have hz (j : Fin b) : (∑ k, c k * X k j) = 0 := by
      have h := congrFun hc j
      simpa [Finset.sum_apply] using h
    have hx (k : Fin v) : d k * c k + (lam : ℝ) * (∑ l, c l) = 0 := by
      calc
        _ = ∑ l, c l * (∑ j, X l j * X k j) := by
          simp_rw [hgram, mul_add, Finset.sum_add_distrib, mul_ite, mul_zero]
          rw [Finset.sum_ite_eq', ← Finset.sum_mul]
          simp
          ring
        _ = ∑ j, (∑ l, c l * X l j) * X k j := by
          simp_rw [Finset.mul_sum, Finset.sum_mul]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ => by ring))
        _ = 0 := by simp [hz]
    have he : (∑ k, d k * (c k)^2) + (lam : ℝ) * (∑ k, c k)^2 = 0 := by
      calc
        _ = ∑ k, (d k * (c k)^2 + c k * ((lam : ℝ) * (∑ l, c l))) := by
          rw [Finset.sum_add_distrib, ← Finset.sum_mul]
          ring
        _ = ∑ k, c k * (d k * c k + (lam : ℝ) * (∑ l, c l)) :=
          Finset.sum_congr rfl (fun _ _ => by ring)
        _ = 0 := by simp [hx]
    by_contra hi
    have hp : 0 < d i * (c i)^2 := mul_pos (hd i) (sq_pos_of_ne_zero hi)
    have hs : d i * (c i)^2 ≤ ∑ k, d k * (c k)^2 :=
      Finset.single_le_sum (fun k _ => mul_nonneg (hd k).le (sq_nonneg _)) (Finset.mem_univ i)
    have hnn : 0 ≤ (lam : ℝ) * (∑ k, c k)^2 := mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)
    linarith only [he, hp, hs, hnn]
  simpa using hlin.fintype_card_le_finrank
end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_theorem
