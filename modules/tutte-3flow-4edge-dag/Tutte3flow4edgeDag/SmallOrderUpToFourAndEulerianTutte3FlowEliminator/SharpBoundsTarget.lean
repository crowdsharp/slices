import Tutte3flow4edgeDag.Specs
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
import Mathlib.Tactic.Ring

namespace Tutte3flow4edgeDag.SmallOrderUpToFourAndEulerianTutte3FlowEliminator

open Tutte3flow4edgeDag.Specs
open scoped Classical

private noncomputable def neighbors {n : ℕ} (G : SimpleGraph (Fin n)) (u : Fin n) :
    Finset (Fin n) := Finset.univ.filter (G.Adj u)

private def indicator {n : ℕ} (a u : Fin n) : ℤ := if u = a then 1 else 0

private theorem orient_with_boundary {n : ℕ} (G : SimpleGraph (Fin n)) (s t : Fin n)
    (parity : ∀ u, ((neighbors G u).card : ℤ) % 2 = (indicator s u - indicator t u) % 2) :
    ∃ f : Fin n → Fin n → ℤ,
      (∀ u v, f u v = -f v u) ∧ (∀ u v, ¬G.Adj u v → f u v = 0) ∧
      (∀ u v, G.Adj u v → |f u v| = 1) ∧
      (∀ u, (∑ v, f u v) = indicator s u - indicator t u) := by
  classical
  generalize hk : Nat.card G.edgeSet = k
  induction k using Nat.strong_induction_on generalizing G s t with
  | ind k ih =>
    have step (a b c : Fin n) (hab : G.Adj a b)
        (hpar : ∀ u, ((neighbors G u).card : ℤ) % 2 =
          (indicator a u - indicator c u) % 2) :
        ∃ f : Fin n → Fin n → ℤ,
          (∀ u v, f u v = -f v u) ∧ (∀ u v, ¬G.Adj u v → f u v = 0) ∧
          (∀ u v, G.Adj u v → |f u v| = 1) ∧
          (∀ u, (∑ v, f u v) = indicator a u - indicator c u) := by
      let H := G.deleteEdges ({s(a, b)} : Finset (Sym2 (Fin n)))
      have hne := hab.ne
      have adj (u v : Fin n) : H.Adj u v ↔ G.Adj u v ∧
          ¬ ((u = a ∧ v = b) ∨ (u = b ∧ v = a)) := by
        simp [H, SimpleGraph.deleteEdges_adj]
      have measure : Nat.card H.edgeSet < k := by
        rw [← hk, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
          ← SimpleGraph.edgeFinset_card, ← SimpleGraph.edgeFinset_card,
          show H.edgeFinset = G.edgeFinset.erase s(a, b) by
          simp [H, Finset.sdiff_singleton_eq_erase]]
        exact Finset.card_erase_lt_of_mem (by simpa using hab)
      have degree (u : Fin n) : ((neighbors G u).card : ℤ) =
          ((neighbors H u).card : ℤ) + indicator a u + indicator b u := by
        by_cases ha : u = a
        · subst u
          have he : neighbors H a = (neighbors G a).erase b := by
            ext v
            simp [neighbors, adj, hne, and_comm]
          have hm : b ∈ neighbors G a := by simpa [neighbors] using hab
          have hpos := Finset.card_pos.mpr ⟨b, hm⟩
          simp [he, Finset.card_erase_of_mem hm, indicator, hne]
          omega
        · by_cases hb : u = b
          · subst u
            have he : neighbors H b = (neighbors G b).erase a := by
              ext v
              simp [neighbors, adj, hne.symm, and_comm]
            have hm : a ∈ neighbors G b := by simpa [neighbors] using hab.symm
            have hpos := Finset.card_pos.mpr ⟨a, hm⟩
            simp [he, Finset.card_erase_of_mem hm, indicator, hne.symm]
            omega
          · have he : neighbors H u = neighbors G u := by
              ext v
              simp [neighbors, adj, ha, hb]
            simp [he, indicator, ha, hb]
      have parityH (u : Fin n) : ((neighbors H u).card : ℤ) % 2 =
          (indicator b u - indicator c u) % 2 := by
        have hd := degree u
        have hp := hpar u
        simp only [indicator] at hd hp ⊢
        split_ifs at hd hp ⊢ <;> omega
      obtain ⟨g, hanti, hzero, hunit, hsum⟩ := ih _ measure H b c parityH rfl
      let edge (u v : Fin n) := indicator a u * indicator b v - indicator b u * indicator a v
      have edge_zero (u v : Fin n) (he : ¬ ((u = a ∧ v = b) ∨ (u = b ∧ v = a))) :
          edge u v = 0 := by
        have first : indicator a u * indicator b v = 0 := by
          by_cases hu : u = a
          · have hv : v ≠ b := fun h => he (Or.inl ⟨hu, h⟩)
            simp [indicator, hv]
          · simp [indicator, hu]
        have second : indicator b u * indicator a v = 0 := by
          by_cases hu : u = b
          · have hv : v ≠ a := fun h => he (Or.inr ⟨hu, h⟩)
            simp [indicator, hv]
          · simp [indicator, hu]
        simp [edge, first, second]
      refine ⟨fun u v => g u v + edge u v, ?_, ?_, ?_, ?_⟩
      · intro u v
        change g u v + edge u v = -(g v u + edge v u)
        rw [hanti u v]
        dsimp [edge]
        ring
      · intro u v huv
        change g u v + edge u v = 0
        have he : ¬ ((u = a ∧ v = b) ∨ (u = b ∧ v = a)) := by
          rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
          · exact huv hab
          · exact huv hab.symm
        rw [hzero u v (fun h => huv ((adj u v).mp h).1), edge_zero u v he, add_zero]
      · intro u v huv
        change |g u v + edge u v| = 1
        by_cases he : (u = a ∧ v = b) ∨ (u = b ∧ v = a)
        · rw [hzero u v (fun h => ((adj u v).mp h).2 he), zero_add]
          rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · simp [edge, indicator, hne, hne.symm]
          · simp [edge, indicator, hne, hne.symm]
        · rw [edge_zero u v he, add_zero]
          exact hunit u v ((adj u v).mpr ⟨huv, he⟩)
      · intro u
        change (∑ v, (g u v + edge u v)) = _
        rw [Finset.sum_add_distrib, hsum]
        have sum_indicator (a : Fin n) : (∑ v, indicator a v) = 1 := by simp [indicator]
        have sum_edge : (∑ v, edge u v) = indicator a u - indicator b u := by
          simp only [edge, Finset.sum_sub_distrib, ← Finset.mul_sum, sum_indicator, mul_one]
        rw [sum_edge]
        ring
    by_cases hst : s = t
    · subst t
      by_cases he : ∃ a b, G.Adj a b
      · obtain ⟨a, b, hab⟩ := he
        simpa only [sub_self] using step a b a hab (by simpa only [sub_self] using parity)
      · exact ⟨fun _ _ => 0, by simp, by simp,
          fun u v h => False.elim (he ⟨u, v, h⟩), by simp⟩
    · have hodd : ((neighbors G s).card : ℤ) % 2 = 1 := by
        simpa [indicator, hst] using parity s
      have hpos : 0 < (neighbors G s).card := by omega
      obtain ⟨b, hb⟩ := Finset.card_pos.mp hpos
      exact step s b t (by simpa [neighbors] using hb) parity

theorem n_le4_eulerian_3flow_ok : SmallOrderUpToFourAndEulerianTutte3FlowEliminatorSpec := by
  classical
  constructor
  · intro n G hn hsmall hfour
    let u : Fin n := ⟨0, by omega⟩
    have hc := hfour {u} (Finset.singleton_nonempty u) (by simpa using (show 1 < n by omega))
    let cut := Finset.univ.filter (fun p : Fin n × Fin n =>
      p.1 ∈ ({u} : Finset _) ∧ p.2 ∉ ({u} : Finset _) ∧ G.Adj p.1 p.2)
    have hcard : cut.card ≤ (Finset.univ.erase u).card := by
      apply Finset.card_le_card_of_injOn Prod.snd
      · intro p hp
        exact Finset.mem_erase.mpr ⟨by
          simpa [cut] using (Finset.mem_filter.mp hp).2.2.1, Finset.mem_univ _⟩
      · intro p hp q hq he
        apply Prod.ext _ he
        have hp₁ : p.1 = u := Finset.mem_singleton.mp (Finset.mem_filter.mp hp).2.1
        have hq₁ : q.1 = u := Finset.mem_singleton.mp (Finset.mem_filter.mp hq).2.1
        exact hp₁.trans hq₁.symm
    rw [Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ, Fintype.card_fin] at hcard
    change 4 ≤ cut.card at hc
    omega
  · intro n G hn heven
    let u : Fin n := ⟨0, by omega⟩
    have hpar (v : Fin n) : ((neighbors G v).card : ℤ) % 2 = (indicator u v - indicator u v) % 2 := by
      have h := heven v
      change (neighbors G v).card % 2 = 0 at h
      simp only [sub_self, Int.zero_emod]
      omega
    obtain ⟨f, ha, hz, hu, hs⟩ := orient_with_boundary G u u hpar
    exact ⟨f, ha, hz, fun a b hab => by rw [hu a b hab]; decide,
      fun a => by simpa only [sub_self] using hs a⟩

#print axioms n_le4_eulerian_3flow_ok

end Tutte3flow4edgeDag.SmallOrderUpToFourAndEulerianTutte3FlowEliminator
