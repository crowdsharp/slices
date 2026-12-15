import ErdosGallaiGraphicDag.Specs
import Mathlib.Algebra.Order.BigOperators.Group.Finset
namespace ErdosGallaiGraphicDag.DegreeCapAndZeroBaseAdapter
open ErdosGallaiGraphicDag.Specs
theorem degree_cap_zero_base_ok : DegreeCapAndZeroBaseAdapterSpec := by
  intro n d hmono hEG
  constructor
  · intro hzero
    refine ⟨fun _ _ => false, fun _ => rfl, fun _ _ => rfl, ?_⟩
    intro u
    have hu : d u ≤ ∑ i : Fin n, d i :=
      Finset.single_le_sum (fun i _ => Nat.zero_le (d i)) (Finset.mem_univ u)
    have hz : d u = 0 := by omega
    simp [hz]
  · intro i
    let o : Fin n := ⟨0, Nat.zero_lt_of_lt i.isLt⟩
    have hn : 1 ≤ n := Nat.succ_le_of_lt o.isLt
    have hprefix : Finset.univ.filter (fun j : Fin n => j.val < 1) = {o} := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · intro hj
        apply Fin.ext
        change j.val = 0
        omega
      · rintro rfl
        exact Nat.zero_lt_one
    have htail : Finset.univ.filter (fun j : Fin n => 1 ≤ j.val) = Finset.univ.erase o := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true]
      constructor
      · intro hj he
        subst j
        change 1 ≤ 0 at hj
        omega
      · intro hj
        by_contra h
        apply hj
        apply Fin.ext
        change j.val = 0
        omega
    have h := hEG.2 1 (by omega) hn
    rw [hprefix, htail, Finset.sum_singleton] at h
    simp only [Nat.sub_self, Nat.mul_zero, zero_add] at h
    have hsum : (∑ j ∈ Finset.univ.erase o, min (d j) 1) ≤ (Finset.univ.erase o).card := by
      calc
        _ ≤ ∑ _ ∈ Finset.univ.erase o, (1 : ℕ) :=
          Finset.sum_le_sum (fun j _ => min_le_right (d j) 1)
        _ = _ := by simp
    have hcard : (Finset.univ.erase o).card = n - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ o)]
      simp
    have hfirst := hmono o i (show o.val ≤ i.val from Nat.zero_le _)
    omega
#print axioms degree_cap_zero_base_ok
end ErdosGallaiGraphicDag.DegreeCapAndZeroBaseAdapter
