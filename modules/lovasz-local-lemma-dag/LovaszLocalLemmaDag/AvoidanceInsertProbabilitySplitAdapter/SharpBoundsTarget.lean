import LovaszLocalLemmaDag.Specs
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

open scoped Classical

namespace LovaszLocalLemmaDag.AvoidanceInsertProbabilitySplitAdapter


theorem avoidance_insert_split_ok : LovaszLocalLemmaDag.Specs.AvoidanceInsertProbabilitySplitAdapterSpec := by
  classical
  intro N m P A S i hi
  let F := Finset.univ.filter (fun ω : Fin N => ∀ j ∈ S, ω ∉ A j)
  have hsplit := Finset.sum_filter_add_sum_filter_not F (fun ω => ω ∈ A i) P
  have hbad : F.filter (fun ω => ω ∈ A i) =
      Finset.univ.filter (fun ω : Fin N => ω ∈ A i ∧ ∀ j ∈ S, ω ∉ A j) := by
    ext ω
    simp [F, and_comm]
  have hgood : F.filter (fun ω => ω ∉ A i) =
      Finset.univ.filter (fun ω : Fin N => ∀ j ∈ insert i S, ω ∉ A j) := by
    ext ω
    simp [F, and_comm]
  rw [hbad, hgood] at hsplit
  exact eq_sub_of_add_eq (add_comm _ _ |>.trans hsplit)

end LovaszLocalLemmaDag.AvoidanceInsertProbabilitySplitAdapter
