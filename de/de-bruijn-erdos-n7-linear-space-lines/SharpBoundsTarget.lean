import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

open scoped Classical

namespace SharpBounds

/-- Modular Non-Mathlib Component Constant — De Bruijn–Erdős Non-Collinear 7-Point Linear Space Minimum Line Count (b ≥ C = 7) (`de-bruijn-erdos-n7-linear-space-lines`):
    Exact sharp lower bound C = 7 on the number of lines in a non-collinear linear space on 7 points. -/
def DeBruijnErdosN7LinearSpaceLinesBound (C : ℝ) : Prop :=
  ∀ (b : ℕ) (M : Fin 7 → Fin b → ℕ),
    (∀ i : Fin 7, ∀ j : Fin b, M i j = 0 ∨ M i j = 1) →
    (∀ j : Fin b, ∑ i : Fin 7, M i j ≤ 6) →
    (∀ i₁ i₂ : Fin 7, i₁ ≠ i₂ → ∑ j : Fin b, (M i₁ j) * (M i₂ j) = 1) →
    C ≤ (b : ℝ)

end SharpBounds

namespace SharpBounds
private theorem countIncidences {v b L : ℕ} (M : Fin v → Fin b → ℕ)
    (binary : ∀ i j, M i j = 0 ∨ M i j = 1)
    (pairs : ∀ i t, i ≠ t → ∑ j, M i j * M t j = L) (i : Fin v) :
    (∑ j, M i j * ∑ t, M t j) = (∑ j, M i j) + (v-1)*L := by
  classical
  calc
    _ = ∑ t, ∑ j, M i j * M t j := by simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
    _ = _ := by
      rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
      have off : (∑ t ∈ Finset.univ.erase i, ∑ j, M i j * M t j) =
          ∑ _t ∈ (Finset.univ : Finset (Fin v)).erase i, L := by
        apply Finset.sum_congr rfl
        intro t ht
        exact pairs i t (Finset.ne_of_mem_erase ht).symm
      have diag : (∑ j, M i j * M i j) = ∑ j, M i j := by
        apply Finset.sum_congr rfl
        intro j _
        rcases binary i j with h | h <;> simp [h]
      rw [off,diag,Finset.sum_const,Finset.card_erase_of_mem (Finset.mem_univ i),
        Finset.card_univ,Fintype.card_fin, nsmul_eq_mul,add_comm]
      simp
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
theorem target_bound : DeBruijnErdosN7LinearSpaceLinesBound (7) := by
  intro b M bits cap pairs
  have more (i : Fin 7) : 1 < ∑ j, M i j := by
    have h := countIncidences M bits pairs i
    have hu : (∑ j, M i j * ∑ t, M t j) ≤ (∑ j, M i j) * 6 := by
      rw [Finset.sum_mul]
      apply Finset.sum_le_sum
      intro j _
      exact Nat.mul_le_mul_left _ (cap j)
    omega
  exact_mod_cast fisherRank M bits more pairs
end SharpBounds

#print axioms SharpBounds.target_bound
