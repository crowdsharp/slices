import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import CaccettaHaggkvistDag.Specs
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Tactic.FinCases

open scoped Classical

namespace CaccettaHaggkvistDag.DenseHalfOutdegreeDigonEliminator

open scoped BigOperators
theorem dense_half_digon_caccetta_ok : CaccettaHaggkvistDag.Specs.DenseHalfOutdegreeDigonEliminatorSpec := by
  intro n d arc hn hd hHalf hloop hdeg
  let O (u : Fin n) := Finset.univ.filter fun v => arc u v = true
  let I (u : Fin n) := Finset.univ.filter fun v => arc v u = true
  have hSize (u : Fin n) : (O u).card ≤ n - 1 := by
    have hSub : O u ⊆ Finset.univ.erase u := by
      intro v hv
      have he : v ≠ u := fun hvu => by subst v; simp [O, hloop] at hv
      exact Finset.mem_erase.mpr ⟨he, Finset.mem_univ _⟩
    simpa using Finset.card_le_card hSub
  have hDN : d < n := by
    have hu := (hdeg ⟨0, by omega⟩).trans (hSize ⟨0, by omega⟩)
    omega
  have hex : ∃ u v : Fin n, arc u v = true ∧ arc v u = true := by
    by_contra h
    have hunion (u : Fin n) : (O u).card + (I u).card ≤ n - 1 := by
      have hDis : Disjoint (O u) (I u) :=
        Finset.disjoint_left.mpr fun v hv hw => h ⟨u, v, (Finset.mem_filter.mp hv).2,
          (Finset.mem_filter.mp hw).2⟩
      rw [← Finset.card_union_of_disjoint hDis]
      have hSub : O u ∪ I u ⊆ Finset.univ.erase u := by
        intro v hv
        have he : v ≠ u := fun hvu => by subst v; simp [O, I, hloop] at hv
        exact Finset.mem_erase.mpr ⟨he, Finset.mem_univ _⟩
      simpa using Finset.card_le_card hSub
    have hs : (∑ u, (I u).card) = ∑ u, (O u).card := by
      calc
        _ = ∑ u : Fin n, ∑ v : Fin n, if arc v u = true then 1 else 0 := by simp [I, Finset.sum_boole]
        _ = ∑ v : Fin n, ∑ u : Fin n, if arc v u = true then 1 else 0 := Finset.sum_comm
        _ = _ := by simp [O, Finset.sum_boole]
    have hlo : n * d ≤ ∑ u : Fin n, (O u).card := by
      simpa using (Finset.sum_le_sum (s := (Finset.univ : Finset (Fin n))) (fun u _ => hdeg u))
    have hhi : 2 * (∑ u : Fin n, (O u).card) ≤ n * (n - 1) := by
      have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin n))) (fun u _ => hunion u)
      rw [Finset.sum_add_distrib, hs] at hsum
      simpa [two_mul] using hsum
    have h₁ : n * n ≤ 2 * (∑ u : Fin n, (O u).card) := by
      calc n * n ≤ n * (2 * d) := Nat.mul_le_mul_left _ hHalf
      _ = 2 * (n * d) := by ac_rfl
      _ ≤ _ := Nat.mul_le_mul_left _ hlo
    exact (not_le_of_gt (Nat.mul_lt_mul_of_pos_left (by omega) (by omega : 0 < n))) (h₁.trans hhi)
  obtain ⟨u, v, huv, hvu⟩ := hex
  have hne : u ≠ v := by
    intro h
    subst v
    simp [hloop] at huv
  let c (i : ℕ) : Fin n := if i = 0 then u else v
  refine ⟨2, c, by decide, by simpa using hDN, ?_, ?_⟩
  · intro i j hi hj he
    have hI : i = 0 ∨ i = 1 := by omega
    have hJ : j = 0 ∨ j = 1 := by omega
    rcases hI with rfl | rfl <;> rcases hJ with rfl | rfl <;> simp [c, hne, hne.symm] at he ⊢
  · intro i hi
    rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;> simp [c, huv, hvu]

end CaccettaHaggkvistDag.DenseHalfOutdegreeDigonEliminator
