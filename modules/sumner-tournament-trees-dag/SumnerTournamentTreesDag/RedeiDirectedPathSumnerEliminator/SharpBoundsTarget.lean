import SumnerTournamentTreesDag.Specs
import Mathlib.Data.List.Chain
import Mathlib.Data.Fin.Embedding

open scoped Classical

namespace SumnerTournamentTreesDag.RedeiDirectedPathSumnerEliminator

private theorem insert_path {α : Type} (arc : α → α → Bool)
    (hT : ∀ a b, a≠b → arc a b=true ∨ arc b a=true) (a : α) (l : List α)
    (ha : a∉l) (hl : l.IsChain (fun u v => arc u v=true)) :
    ∃ q : List α, q.Perm (a::l) ∧ q.IsChain (fun u v => arc u v=true) ∧
      (q.head?=some a ∨ q.head?=l.head?) := by
  induction l with
  | nil => exact ⟨[a],List.Perm.refl _,by simp,Or.inl rfl⟩
  | cons b l ih =>
    have hne : a≠b := fun h => ha (by simp [h])
    by_cases h : arc a b=true
    · exact ⟨a :: b :: l, .refl _, List.isChain_cons_cons.mpr ⟨h, hl⟩, Or.inl rfl⟩
    · have hba := (hT a b hne).resolve_left h
      have hal : a∉l := fun hh => ha (List.mem_cons_of_mem _ hh)
      obtain ⟨q,hq,hqc,hhead⟩ := ih hal hl.tail
      refine ⟨b::q,(List.Perm.cons b hq).trans (List.Perm.swap a b l),hqc.cons ?_,Or.inr rfl⟩
      intro z hz
      rcases hhead with h'|h'
      · rw [h'] at hz
        have hz' : a=z := by simpa using hz
        simpa only [← hz'] using hba
      · rw [h'] at hz
        exact hl.rel_head? hz

private theorem reorder_path {α : Type} (arc : α → α → Bool)
    (hT : ∀ a b, a≠b → arc a b=true ∨ arc b a=true) (l : List α) (hl : l.Nodup) :
    ∃ q : List α, q.Perm l ∧ q.IsChain (fun u v => arc u v=true) := by
  induction l with
  | nil => exact ⟨[],List.Perm.refl _,by simp⟩
  | cons a l ih =>
    obtain ⟨ha,hnd⟩ := List.nodup_cons.mp hl
    obtain ⟨q,hq,hc⟩ := ih hnd
    have ha' : a∉q := fun h => ha (hq.mem_iff.mp h)
    obtain ⟨r,hr,hrc,_⟩ := insert_path arc hT a q ha' hc
    exact ⟨r,hr.trans (List.Perm.cons a hq),hrc⟩

theorem redei_path_sumner_ok : SumnerTournamentTreesDag.Specs.RedeiDirectedPathSumnerEliminatorSpec := by
  intro n hn tour htot parent hp
  classical
  let m := 2 * n - 2
  let arc (x y : Fin m) : Bool := decide (tour x y)
  have ha (x y : Fin m) (hxy : x ≠ y) : arc x y = true ∨ arc y x = true := by
    rcases htot x y hxy with h | h
    · exact Or.inl (by simpa [arc] using h.1)
    · exact Or.inr (by simpa [arc] using h.1)
  let i : Fin n ↪ Fin m := Fin.castLEEmb (by dsimp [m]; omega)
  let l := (List.finRange n).map i
  have hl : l.Nodup := (List.nodup_finRange _).map i.injective
  obtain ⟨q, hq, hchain⟩ := reorder_path arc ha l hl
  have hlen : q.length = n := by simpa [l] using hq.length_eq
  have hnd := hq.nodup_iff.mpr hl
  let e : Fin n ↪ Fin m := ⟨fun j => q.get (Fin.cast hlen.symm j),
    hnd.injective_get.comp (Fin.cast_injective hlen.symm)⟩
  refine ⟨e, fun j hj => ?_⟩
  have hjlen : (parent j).val + 1 < q.length := by rw [hlen, hp j hj]; exact j.isLt
  have h := (List.isChain_iff_getElem.mp hchain) (parent j).val hjlen
  suffices hArc : arc (e (parent j)) (e j) = true by simpa [arc] using hArc
  change arc (q[(parent j).val]'(by omega)) (q[j.val]'(by rw [hlen]; exact j.isLt)) = true
  simpa only [hp j hj] using h

end SumnerTournamentTreesDag.RedeiDirectedPathSumnerEliminator
