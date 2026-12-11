import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

open scoped Classical

namespace SharpBounds

/-- Modular Non-Mathlib Component Constant — Fisher Non-Uniform Pairwise Balanced Design Block-to-Point Ratio Floor (b / v ≥ C = 1) (`fisher-bibd-block-point-ratio-floor`):
    Exact sharp constant C = 1 in Fisher's Inequality b >= C * v. -/
def FisherBibdBlockPointRatioFloorBound (C : ℝ) : Prop :=
  ∀ (v b lam : ℕ) (M : Fin v → Fin b → ℕ),
    2 ≤ v → 1 ≤ lam →
    (∀ i : Fin v, ∀ j : Fin b, M i j = 0 ∨ M i j = 1) →
    (∀ i : Fin v, lam < ∑ j : Fin b, M i j) →
    (∀ i₁ i₂ : Fin v, i₁ ≠ i₂ → ∑ j : Fin b, (M i₁ j) * (M i₂ j) = lam) →
    C * (v : ℝ) ≤ (b : ℝ)

end SharpBounds

namespace SharpBounds
private theorem fisherRank {v b L : ℕ} (M : Fin v → Fin b → ℕ)
    (binary : ∀ i j, M i j = 0 ∨ M i j = 1)
    (more : ∀ i, L < ∑ j, M i j)
    (pairs : ∀ i t, i ≠ t → ∑ j, M i j * M t j = L) : v ≤ b := by
  classical
  let R (i : Fin v) (j : Fin b) : ℝ := M i j
  let r (i : Fin v) : ℝ := ∑ j, R i j
  have pos (i : Fin v) : 0 < r i - L := by
    apply sub_pos.mpr
    dsimp [r,R]
    exact_mod_cast more i
  have gram (t i : Fin v) : (∑ j, R t j * R i j) = L + (if t=i then r i-L else 0) := by
    by_cases he : t=i
    · subst t
      simp only [if_true, add_sub_cancel]
      change (∑ j, R i j * R i j) = _
      have hdiag : (∑ j, R i j * R i j) = r i := by
        apply Finset.sum_congr rfl
        intro j _
        rcases binary i j with h | h <;> simp [R,h]
      rw [hdiag]
    · simp only [if_neg he,add_zero]
      dsimp [R]
      exact_mod_cast pairs t i he
  have ind : LinearIndependent ℝ R := by
    apply Fintype.linearIndependent_iff.mpr
    intro c hzero i
    have column (j : Fin b) : ∑ t, c t * R t j = 0 := by
      simpa [Finset.sum_apply] using congrFun hzero j
    let S := ∑ t, c t
    have relation (p : Fin v) : 0 = S * L + c p * (r p - L) := by
      calc
        0 = ∑ j, (∑ t, c t * R t j) * R p j := by simp [column]
        _ = ∑ t, c t * ∑ j, R t j * R p j := by
          simp_rw [Finset.sum_mul,Finset.mul_sum,mul_assoc]
          rw [Finset.sum_comm]
        _ = _ := by
          simp only [gram,mul_add,Finset.sum_add_distrib,← Finset.sum_mul,mul_ite,mul_zero,
            Finset.sum_ite_eq', Finset.mem_univ, if_true,S]
    have hL : (0 : ℝ) ≤ L := Nat.cast_nonneg _
    have hS : S = 0 := by
      rcases le_total 0 S with hs | hs
      · have hnon (t : Fin v) : c t ≤ 0 := by
          by_contra! ht
          linarith only [relation t,mul_nonneg hs hL,mul_pos ht (pos t)]
        exact le_antisymm (Finset.sum_nonpos (fun t _ => hnon t)) hs
      · have hnon (t : Fin v) : 0 ≤ c t := by
          by_contra! ht
          linarith only [relation t,mul_nonpos_of_nonpos_of_nonneg hs hL,mul_neg_of_neg_of_pos ht (pos t)]
        exact le_antisymm hs (Finset.sum_nonneg (fun t _ => hnon t))
    have hi := relation i
    rw [hS,zero_mul,zero_add] at hi
    exact (mul_eq_zero.mp hi.symm).resolve_right (pos i).ne'
  simpa using ind.fintype_card_le_finrank
theorem target_bound : FisherBibdBlockPointRatioFloorBound (1) := by
  intro v b L M _ _ bits more pairs
  rw [one_mul]
  exact_mod_cast fisherRank M bits more pairs
end SharpBounds

#print axioms SharpBounds.target_bound
