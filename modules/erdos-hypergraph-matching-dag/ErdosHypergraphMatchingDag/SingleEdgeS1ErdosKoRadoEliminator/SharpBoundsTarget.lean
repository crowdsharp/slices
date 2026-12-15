import ErdosHypergraphMatchingDag.Specs
import Mathlib.Combinatorics.SetFamily.KruskalKatona

open scoped Classical

namespace ErdosHypergraphMatchingDag.SingleEdgeS1ErdosKoRadoEliminator


theorem s1_ekr_matching_ok : ErdosHypergraphMatchingDag.Specs.SingleEdgeS1ErdosKoRadoEliminatorSpec := by
  intro n k hk hn F hF hM
  have hint : (F : Set (Finset (Fin n))).Intersecting := by
    intro a ha b hb hd
    by_cases he : a = b
    · subst b
      have hz : a.card = 0 := Finset.card_eq_zero.mpr (disjoint_self.mp hd)
      have hka := hF a ha
      omega
    · apply hM
      refine ⟨{a,b}, ?_, by simp [he], ?_⟩
      · intro e he
        simp only [Finset.mem_insert, Finset.mem_singleton] at he
        rcases he with rfl | rfl
        · exact ha
        · exact hb
      · intro x hx y hy hxy
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
        rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
        · exact (hxy rfl).elim
        · exact hd
        · exact hd.symm
        · exact (hxy rfl).elim
  have hchoose : n.choose k - (n-1).choose k = (n-1).choose (k-1) := by
    have H := Nat.choose_succ_succ (n-1) (k-1)
    rw [show (n-1).succ = n by omega, show (k-1).succ = k by omega] at H
    omega
  exact (Finset.erdos_ko_rado hint (fun e he => hF e he) (by omega)).trans
    (by rw [hchoose]; exact le_max_left _ _)

end ErdosHypergraphMatchingDag.SingleEdgeS1ErdosKoRadoEliminator
