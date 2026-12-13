import KotzigUniquePathDag.Specs
import Mathlib.Data.Fintype.Card

open scoped Classical

namespace KotzigUniquePathDag.FewVerticesBelowKPlusOneKotzigEliminator


theorem n_le_k_kotzig_pk_ok : KotzigUniquePathDag.Specs.FewVerticesBelowKPlusOneKotzigEliminatorSpec := by
  intro k n adj _ hn hnk h
  let u : Fin n := ⟨0, by omega⟩
  let v : Fin n := ⟨1, by omega⟩
  have huv : u ≠ v := by
    intro he
    have hval := congrArg Fin.val he
    simp [u, v] at hval
  let paths := Finset.univ.filter (fun p : Fin (k + 1) → Fin n =>
    p 0 = u ∧ p (Fin.last k) = v ∧ Function.Injective p ∧
    ∀ t : Fin k, adj (p t.castSucc) (p t.succ) = true)
  have hcard : paths.card = 1 := h.2.2 u v huv
  obtain ⟨p, hp⟩ := Finset.card_pos.mp (show 0 < paths.card by omega)
  have hle := Fintype.card_le_of_injective p (Finset.mem_filter.mp hp).2.2.2.1
  simp only [Fintype.card_fin] at hle
  omega

end KotzigUniquePathDag.FewVerticesBelowKPlusOneKotzigEliminator
