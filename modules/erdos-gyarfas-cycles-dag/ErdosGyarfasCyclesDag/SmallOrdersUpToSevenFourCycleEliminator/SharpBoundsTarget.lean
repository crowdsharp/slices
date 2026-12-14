import ErdosGyarfasCyclesDag.Specs
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

open scoped Classical

namespace ErdosGyarfasCyclesDag.SmallOrdersUpToSevenFourCycleEliminator


theorem small_orders_seven_c4_ok : ErdosGyarfasCyclesDag.Specs.SmallOrdersUpToSevenFourCycleEliminatorSpec := by

  intro minOrder cherry n adj hn hn7 hloop hsym hdeg
  let d (u : Fin n) := (Finset.univ.filter (fun v => adj u v = true)).card
  let w (u : Fin n) := d u * (d u - 1)
  have hw (u : Fin n) : 6 ≤ w u := by
    change 3*2 ≤ d u * (d u-1)
    have h3 : 3 ≤ d u := hdeg u
    exact Nat.mul_le_mul h3 (by omega)
  apply cherry n adj hloop hsym
  change n * (n-1) < ∑ u : Fin n, w u
  by_cases he : n = 7
  · subst n
    let G : SimpleGraph (Fin 7) := {
      Adj := fun u v => adj u v = true
      symm := ⟨by intro u v hu; exact (hsym v u).trans hu⟩
      loopless := ⟨fun u hu => by rw [hloop u] at hu; cases hu⟩
    }
    have hd (u : Fin 7) : G.degree u = d u := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.neighborFinset_eq_filter]
    have hFour : ∃ u : Fin 7, 4 ≤ d u := by
      by_contra hbad
      have h3 (u : Fin 7) : d u = 3 := by
        have hmin : 3 ≤ d u := hdeg u
        have hmax : d u < 4 := Nat.lt_of_not_ge (fun hu => hbad ⟨u, hu⟩)
        omega
      have hs := G.sum_degrees_eq_twice_card_edges
      simp only [hd, h3, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hs
      omega
    obtain ⟨u, hu⟩ := hFour
    have hu' : 12 ≤ w u := by
      change 4*3 ≤ d u * (d u-1)
      exact Nat.mul_le_mul hu (by omega)
    have hs : (∑ _v : Fin 7, 6) < ∑ v : Fin 7, w v :=
      Finset.sum_lt_sum (fun v _ => hw v) ⟨u, Finset.mem_univ _, by omega⟩
    simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] using hs
  · have hlt : n*(n-1) < n*6 := Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
    have hs : (∑ _v : Fin n, 6) ≤ ∑ v : Fin n, w v := Finset.sum_le_sum fun v _ => hw v
    exact hlt.trans_le (by simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] using hs)


end ErdosGyarfasCyclesDag.SmallOrdersUpToSevenFourCycleEliminator
