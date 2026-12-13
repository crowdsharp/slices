import BorodinKostochkaDag.Specs
import Mathlib.Data.Fintype.Card

namespace BorodinKostochkaDag.SubMaxMinusTwoDegenerateGreedyEliminator

open Specs

theorem d_minus2_degenerate_bk_ok : SubMaxMinusTwoDegenerateGreedyEliminatorSpec := by
  classical
  rintro n D G hD ⟨rank, hinj, hbound⟩
  have pick (v : Fin n) (prev : ∀ u : Fin n, rank u < rank v → Fin (D - 1)) :
      ∃ c : Fin (D - 1), ∀ u, G.Adj v u → ∀ h : rank u < rank v, c ≠ prev u h := by
    let neighbors := Finset.univ.filter (fun u : Fin n => G.Adj v u ∧ rank u < rank v)
    let used := neighbors.attach.image (fun u => prev u.val (Finset.mem_filter.mp u.property).2.2)
    have hcard := Finset.card_image_le (s := neighbors.attach)
      (f := fun u => prev u.val (Finset.mem_filter.mp u.property).2.2)
    have hstrict : used.card < (Finset.univ : Finset (Fin (D - 1))).card := by
      rw [Finset.card_attach] at hcard
      rw [Finset.card_univ, Fintype.card_fin]
      have := hbound v
      dsimp [used, neighbors] at *
      omega
    obtain ⟨c, _, hc⟩ := Finset.exists_mem_notMem_of_card_lt_card hstrict
    refine ⟨c, ?_⟩
    intro u huv hru he
    have hu : u ∈ neighbors := Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv, hru⟩
    exact hc (Finset.mem_image.mpr ⟨⟨u, hu⟩, Finset.mem_attach _ _, he.symm⟩)
  let wf := (measure rank).wf
  let step (v : Fin n) (prev : ∀ u : Fin n, (measure rank).rel u v → Fin (D - 1)) :=
    (pick v prev).choose
  let col : Fin n → Fin (D - 1) := wf.fix step
  have different (v u : Fin n) (huv : G.Adj v u) (h : rank u < rank v) : col v ≠ col u := by
    have he : col v = step v (fun u _ => col u) := wf.fix_eq step v
    rw [he]
    exact (pick v (fun u _ => col u)).choose_spec u huv h
  refine ⟨col, ?_⟩
  intro u v huv
  rcases lt_or_gt_of_ne (fun he => huv.ne (hinj he)) with h | h
  · exact (different v u huv.symm h).symm
  · exact different u v huv h

#print axioms d_minus2_degenerate_bk_ok

end BorodinKostochkaDag.SubMaxMinusTwoDegenerateGreedyEliminator
