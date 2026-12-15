import ThomassenCycleChordDag.Specs
import Mathlib.Data.Fintype.Card

open scoped Classical

namespace ThomassenCycleChordDag.HamiltonianLongestCycleChordEliminator


theorem hamiltonian_chord_thomassen_ok : ThomassenCycleChordDag.Specs.HamiltonianLongestCycleChordEliminatorSpec := by
  intro hdegree n G hn hconn c _
  classical
  let i : Fin n := ⟨0, by omega⟩
  let next : Fin n := ⟨1, by omega⟩
  let prev : Fin n := ⟨n-1, by omega⟩
  let S : Finset (Fin n) := Finset.univ.filter (fun w => G.Adj (c i) w)
  have hd : 3 ≤ S.card := hdegree G hn hconn (c i)
  have hsmall : ({c next, c prev} : Finset (Fin n)).card ≤ 2 := by
    simpa using Finset.card_insert_le (c next) ({c prev} : Finset (Fin n))
  obtain ⟨w, hw, hnot⟩ := Finset.exists_mem_notMem_of_card_lt_card (show ({c next, c prev} : Finset (Fin n)).card < S.card by omega)
  have hsurj := Finite.injective_iff_surjective.mp c.injective
  obtain ⟨j, rfl⟩ := hsurj w
  have hnext : j ≠ next := by
    rintro rfl
    exact hnot (by simp)
  have hprev : j ≠ prev := by
    rintro rfl
    exact hnot (by simp)
  have hadj := (Finset.mem_filter.mp hw).2
  refine ⟨i,j,?_,?_,fun e => hadj.ne (congrArg c e),hadj⟩
  · intro e
    change (0 + 1) % n = j.val at e
    rw [Nat.mod_eq_of_lt (show 0+1 < n by omega)] at e
    exact hnext (Fin.ext e.symm)
  · intro e
    change (j.val + 1) % n = 0 at e
    have hj := j.isLt
    by_cases hlt : j.val + 1 < n
    · rw [Nat.mod_eq_of_lt hlt] at e
      omega
    · exact hprev (Fin.ext (show j.val = n-1 by omega))

end ThomassenCycleChordDag.HamiltonianLongestCycleChordEliminator
