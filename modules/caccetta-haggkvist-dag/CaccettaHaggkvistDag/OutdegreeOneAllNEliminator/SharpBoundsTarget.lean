import CaccettaHaggkvistDag.Specs
import Mathlib.Data.Fintype.Card
import Mathlib.Dynamics.PeriodicPts.Defs

namespace CaccettaHaggkvistDag.OutdegreeOneAllNEliminator

open Specs

/- Adapts the least-period construction in CrowdSharp lemma 4987, credited to albenweeks. -/

theorem outdegree_one_caccetta_ok : OutdegreeOneAllNEliminatorSpec := by
  intro n arc hn hdiag hdeg
  let D (u v : Fin n) : Prop := arc u v = true
  have hloop (u : Fin n) : ¬ D u u := by simp [D, hdiag]
  classical
  have hex (u : Fin n) : ∃ v, D u v := by
    obtain ⟨v,hv⟩ := Finset.card_pos.mp (hdeg u)
    exact ⟨v,(Finset.mem_filter.mp hv).2⟩
  let f (u : Fin n) := Classical.choose (hex u)
  have hf (u : Fin n) : D u (f u) := Classical.choose_spec (hex u)
  let x : Fin n := ⟨0, by omega⟩
  let g (i : Fin (n+1)) := (f^[i.val]) x
  have hnot : ¬ Function.Injective g := by
    intro h
    have hc := Fintype.card_le_of_injective g h
    simp only [Fintype.card_fin] at hc
    omega
  obtain ⟨i,j,he,hne⟩ : ∃ i j, g i = g j ∧ i ≠ j := by
    by_contra! hh
    exact hnot (fun _ _ h => hh _ _ h)
  have hper (i j : Fin (n+1)) (hij : i < j) (he : g i = g j) :
      ∃ z, z ∈ Function.periodicPts f := by
    refine ⟨g i, Function.mk_mem_periodicPts (n := j.val-i.val) (by omega) ?_⟩
    change (f^[j.val-i.val]) ((f^[i.val]) x) = g i
    rw [← Function.iterate_add_apply, Nat.sub_add_cancel (Fin.le_iff_val_le_val.mp hij.le)]
    exact he.symm
  obtain ⟨z,hz⟩ : ∃ z, z ∈ Function.periodicPts f := by
    rcases lt_or_gt_of_ne hne with hh | hh
    · exact hper i j hh he
    · exact hper j i hh he.symm
  let m := Function.minimalPeriod f z
  have hm : 0 < m := Function.minimalPeriod_pos_of_mem_periodicPts hz
  have hm2 : 2 ≤ m := by
    by_contra! hm'
    have h1 : m = 1 := by omega
    have hfix : f z = z := Function.minimalPeriod_eq_one_iff_isFixedPt.mp h1
    have hr := hf z
    rw [hfix] at hr
    exact hloop z hr
  let c (i : ℕ) := (f^[i]) z
  have hc : Function.Injective (fun i : Fin m => c i.val) := by
    intro i j h
    exact Fin.ext (Function.iterate_injOn_Iio_minimalPeriod i.isLt j.isLt h)
  have hmn : m ≤ n := by simpa using Fintype.card_le_of_injective _ hc
  refine ⟨m, c, hm2, by omega, ?_, ?_⟩
  · intro i j hi hj h
    exact Function.iterate_injOn_Iio_minimalPeriod hi hj h
  · intro j hj
    change D ((f^[j]) z) ((f^[(j+1)%m]) z)
    rw [Function.iterate_mod_minimalPeriod_eq, Function.iterate_succ_apply']
    exact hf _

#print axioms outdegree_one_caccetta_ok

end CaccettaHaggkvistDag.OutdegreeOneAllNEliminator
