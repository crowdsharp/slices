import UlamKellyReconstrDag.Specs
import Mathlib.Logic.Equiv.Basic

namespace UlamKellyReconstrDag.RegularGraphsKellyReconstructionEliminator

open UlamKellyReconstrDag.Specs

private theorem extend_card_equiv {n : ℕ} {u w : Fin n}
    (f : {x : Fin n // x ≠ u} ≃ {y : Fin n // y ≠ w}) :
    ∃ e : Equiv.Perm (Fin n), e u = w ∧ ∀ x (hx : x ≠ u), e x = (f ⟨x, hx⟩).val := by
  classical
  let F (x : Fin n) : Fin n := if h : x ≠ u then (f ⟨x, h⟩).val else w
  let B (y : Fin n) : Fin n := if h : y ≠ w then (f.symm ⟨y, h⟩).val else u
  refine ⟨⟨F, B, ?_, ?_⟩, by simp [F], fun x hx => by simp [F, hx]⟩
  · intro x
    by_cases hx : x = u
    · subst x
      simp [F, B]
    · have hy := (f ⟨x, hx⟩).property
      simp only [F, B, dite_eq_left hx, dite_eq_left hy, Subtype.coe_eta, Equiv.symm_apply_apply]
  · intro y
    by_cases hy : y = w
    · subst y
      simp [F, B]
    · have hx := (f.symm ⟨y, hy⟩).property
      simp only [F, B, dite_eq_left hy, dite_eq_left hx, Subtype.coe_eta, Equiv.apply_symm_apply]

private theorem degree_split {α : Type} [Fintype α] [DecidableEq α]
    (B : α → Bool) (u : α) :
    (Finset.univ.filter (fun v => v ≠ u ∧ B v = true)).card +
      (if B u = true then 1 else 0) = (Finset.univ.filter (fun v => B v = true)).card := by
  let s := Finset.univ.filter (fun v => B v = true)
  have hs : Finset.univ.filter (fun v => v ≠ u ∧ B v = true) = s.erase u := by
    ext v
    simp [s, Finset.mem_erase]
  rw [hs]
  by_cases h : B u = true
  · simp only [h, if_true]
    exact Finset.card_erase_add_one (by simpa [s] using h)
  · have hnot : u ∉ s := by simpa [s] using h
    simp [h, Finset.erase_eq_of_notMem hnot, s]

theorem regular_kelly_recon_ok : RegularGraphsKellyReconstructionEliminatorSpec := by
  classical
  intro hKelly n d G H hn hdiag hsymm hg ⟨π, hdeck⟩
  have hh (w : Fin n) : (Finset.univ.filter (fun j => H w j = true)).card = d := by
    obtain ⟨u, rfl⟩ := π.surjective w
    exact (hKelly n G H π hn hdiag hsymm hdeck u).symm.trans (hg u)
  let u : Fin n := ⟨0, by omega⟩
  obtain ⟨f, hf⟩ := hdeck u
  obtain ⟨e, heu, he⟩ := extend_card_equiv f
  have haway (x y : Fin n) (hx : x ≠ u) (hy : y ≠ u) : G x y = H (e x) (e y) := by
    rw [he x hx, he y hy]
    exact hf ⟨x, hx⟩ ⟨y, hy⟩
  have near (x : Fin n) (hx : x ≠ u) : G x u = H (e x) (e u) := by
    have hcard :
        (Finset.univ.filter (fun j => j ≠ u ∧ G x j = true)).card =
        (Finset.univ.filter (fun j => j ≠ e u ∧ H (e x) j = true)).card := by
      refine Finset.card_equiv e fun y => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, ne_eq, e.apply_eq_iff_eq]
      exact and_congr_right fun hy => by rw [haway x y hx hy]
    have hG := degree_split (G x) u
    have hH := degree_split (H (e x)) (e u)
    rw [hg x] at hG
    rw [hh (e x)] at hH
    cases h₁ : G x u <;> cases h₂ : H (e x) (e u) <;>
      simp only [h₁, h₂, Bool.false_eq_true, if_false, if_true] at hG hH ⊢ <;> omega
  refine ⟨e, ?_⟩
  intro x y
  by_cases hx : x = u <;> by_cases hy : y = u
  · subst x
    subst y
    exact (hdiag u).1.trans (hdiag (e u)).2.symm
  · subst x
    exact (hsymm u y).1.trans ((near y hy).trans (hsymm (e u) (e y)).2.symm)
  · subst y
    exact near x hx
  · exact haway x y hx hy

#print axioms regular_kelly_recon_ok

end UlamKellyReconstrDag.RegularGraphsKellyReconstructionEliminator
