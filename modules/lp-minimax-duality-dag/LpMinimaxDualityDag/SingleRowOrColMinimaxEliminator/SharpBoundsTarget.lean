import LpMinimaxDualityDag.Specs
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

open scoped Classical

namespace LpMinimaxDualityDag.SingleRowOrColMinimaxEliminator


theorem single_row_or_col_minimax_ok : LpMinimaxDualityDag.Specs.SingleRowOrColMinimaxEliminatorSpec := by
  classical
  intro m n A hm hn hs
  let i0 : Fin m := ⟨0, by omega⟩
  let j0 : Fin n := ⟨0, by omega⟩
  have saddle (i : Fin m) (j : Fin n) (hl : ∀ k, A i j ≤ A i k)
      (hr : ∀ k, A k j ≤ A i j) : ∃ (p : Fin m → ℝ) (q : Fin n → ℝ) (v : ℝ),
        (∀ k, 0 ≤ p k) ∧ (∑ k, p k = 1) ∧
        (∀ k, 0 ≤ q k) ∧ (∑ k, q k = 1) ∧
        (∀ k, v ≤ ∑ l, p l * A l k) ∧ (∀ k, (∑ l, A k l * q l) ≤ v) := by
    refine ⟨fun k => if k = i then 1 else 0, fun k => if k = j then 1 else 0,
      A i j, ?_, by simp, ?_, by simp, ?_, ?_⟩
    · intro k
      dsimp only
      split <;> simp
    · intro k
      dsimp only
      split <;> simp
    · intro k
      simpa [ite_mul] using hl k
    · intro k
      simpa [mul_ite] using hr k
  rcases hs with hm1 | hn1
  · obtain ⟨j, _, hj⟩ := Finset.exists_min_image Finset.univ (A i0) ⟨j0, Finset.mem_univ _⟩
    apply saddle i0 j (fun k => hj k (Finset.mem_univ _))
    intro k
    have hk : k = i0 := by apply Fin.ext; have h := k.isLt; simp [i0]; omega
    subst k
    exact le_rfl
  · obtain ⟨i, _, hi⟩ :=
      Finset.exists_max_image Finset.univ (fun k => A k j0) ⟨i0, Finset.mem_univ _⟩
    apply saddle i j0 _ (fun k => hi k (Finset.mem_univ _))
    intro k
    have hk : k = j0 := by apply Fin.ext; have h := k.isLt; simp [j0]; omega
    subst k
    exact le_rfl

end LpMinimaxDualityDag.SingleRowOrColMinimaxEliminator
