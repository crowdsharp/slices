import DvirKakeyaDag.Specs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finsupp.Multiset
import Mathlib.Data.Sym.Card

namespace DvirKakeyaDag.SimplexMonomialCountAdapter
open DvirKakeyaDag.Specs

private theorem mem_box {n d : ℕ} {α : Fin n → ℕ} :
    α ∈ monomialBox n d ↔ (∑ i, α i) ≤ d := by
  simp only [monomialBox, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range]
  exact ⟨And.right, fun h => ⟨fun i => Nat.lt_succ_of_le ((
    Finset.single_le_sum (fun j _ => Nat.zero_le (α j)) (Finset.mem_univ i)).trans h), h⟩⟩

private def slackEquiv (n d : ℕ) :
    (↥(monomialBox n d)) ≃ {β : Fin (n + 1) → ℕ // ∑ i, β i = d} where
  toFun α := ⟨Fin.cons (d - ∑ i, α.1 i) α.1, by
    rw [Fin.sum_univ_succ]
    simpa using Nat.sub_add_cancel (mem_box.mp α.2)⟩
  invFun β := ⟨Fin.tail β.1, mem_box.mpr (by
    have h := β.2
    rw [Fin.sum_univ_succ] at h
    change (∑ i : Fin n, β.1 i.succ) ≤ d
    omega)⟩
  left_inv α := by
    apply Subtype.ext
    funext i
    simp
  right_inv β := by
    apply Subtype.ext
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · have h := β.2
      rw [Fin.sum_univ_succ] at h
      simp only [Fin.cons_zero, Fin.tail]
      omega
    · simp [Fin.tail]

theorem simplex_monomial_count_ok : SimplexMonomialCountAdapterSpec := by
  intro n d _
  let e := (Sym.equivNatSumOfFintype (Fin (n + 1)) d).trans (slackEquiv n d).symm
  have h := Fintype.card_congr e
  rw [Sym.card_sym_eq_choose, Fintype.card_fin, Fintype.card_coe] at h
  rw [show n + 1 + d - 1 = d + n by omega, Nat.choose_symm_add] at h
  exact h.symm

#print axioms simplex_monomial_count_ok
end DvirKakeyaDag.SimplexMonomialCountAdapter
