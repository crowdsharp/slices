import Goldbach.FixedPointRecurrence

/-! Exact ordered accumulation of interval endpoints. No rounding occurs in
interval addition, so the source's left fold equals the finite-set model
when the list has no repeated entries. -/
open scoped BigOperators
namespace Goldbach
namespace FixedPoint

def sumList {ι : Type*} (L : List ι) (f : ι → Interval) : Interval :=
  L.foldl (fun acc p => add acc (f p)) (point 0)

theorem foldl_add_interval {ι : Type*} (L : List ι) (f : ι → Interval) (I : Interval) :
    L.foldl (fun acc p => add acc (f p)) I =
      add I ⟨(L.map (fun p => (f p).lo)).sum,(L.map (fun p => (f p).hi)).sum⟩ := by
  induction L generalizing I with
  | nil => cases I; simp [add]
  | cons a L ih =>
    rw [List.foldl_cons,ih]
    simp only [List.map_cons,List.sum_cons]
    cases I
    simp [add,add_assoc]

theorem sumList_endpoints {ι : Type*} (L : List ι) (f : ι → Interval) :
    sumList L f = ⟨(L.map (fun p => (f p).lo)).sum,(L.map (fun p => (f p).hi)).sum⟩ := by
  rw [sumList,foldl_add_interval]
  simp [add,point]

theorem sumList_eq_sumInterval {ι : Type*} [DecidableEq ι]
    {L : List ι} (hL : L.Nodup) (f : ι → Interval) :
    sumList L f = sumInterval L.toFinset f := by
  rw [sumList_endpoints]
  simp only [sumInterval,List.sum_toFinset _ hL]

theorem sumList_congr {ι : Type*} {L : List ι} {f g : ι → Interval}
    (h : ∀ p ∈ L, f p = g p) : sumList L f = sumList L g := by
  rw [sumList_endpoints,sumList_endpoints]
  have hl : L.map (fun p => (f p).lo) = L.map (fun p => (g p).lo) :=
    List.map_congr_left (fun p hp => congrArg Interval.lo (h p hp))
  have hh : L.map (fun p => (f p).hi) = L.map (fun p => (g p).hi) :=
    List.map_congr_left (fun p hp => congrArg Interval.hi (h p hp))
  rw [hl,hh]

theorem sumList_map {ι κ : Type*} (L : List ι) (g : ι → κ) (f : κ → Interval) :
    sumList (L.map g) f = sumList L (fun p => f (g p)) := by
  simp only [sumList_endpoints,List.map_map,Function.comp_def]

end FixedPoint
end Goldbach
