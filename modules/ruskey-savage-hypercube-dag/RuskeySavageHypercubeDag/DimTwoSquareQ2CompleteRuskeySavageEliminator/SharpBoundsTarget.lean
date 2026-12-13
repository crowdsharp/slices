import RuskeySavageHypercubeDag.Specs
import Mathlib.Data.Fintype.Pi

namespace RuskeySavageHypercubeDag.DimTwoSquareQ2CompleteRuskeySavageEliminator

open Specs

private def gray (i : Fin 4) (j : Fin 2) : Bool :=
  if j = 0 then decide (i.val = 1 ∨ i.val = 2) else decide (2 ≤ i.val)

private theorem gray_bijective : Function.Bijective gray := by
  unfold Function.Bijective Function.Injective Function.Surjective
  decide

private theorem gray_cycle :
    ∀ i j : Fin 4, j.val = (i.val + 1) % 4 → isHypercubeEdge (gray i) (gray j) := by
  unfold isHypercubeEdge
  decide

private theorem gray_contains_all :
    ∀ i j : Fin 4, isHypercubeEdge (gray i) (gray j) →
      j.val = (i.val + 1) % 4 ∨ i.val = (j.val + 1) % 4 := by
  unfold isHypercubeEdge
  decide

theorem d2_q2_ruskey_savage_ok : DimTwoSquareQ2CompleteRuskeySavageEliminatorSpec := by
  intro M hM _
  let f : Fin 4 ≃ (Fin 2 → Bool) := Equiv.ofBijective gray gray_bijective
  refine ⟨Equiv.refl _, f, ?_, ?_⟩
  · exact gray_cycle
  · intro e he
    let i := f.symm e.1
    let j := f.symm e.2
    have hi : gray i = e.1 := f.apply_symm_apply e.1
    have hj : gray j = e.2 := f.apply_symm_apply e.2
    have hadj : isHypercubeEdge (gray i) (gray j) := by
      rw [hi, hj]
      exact hM e he
    rcases gray_contains_all i j hadj with hij | hji
    · exact ⟨i, j, hij, Or.inl ⟨hi, hj⟩⟩
    · exact ⟨j, i, hji, Or.inr ⟨hj, hi⟩⟩

#print axioms d2_q2_ruskey_savage_ok

end RuskeySavageHypercubeDag.DimTwoSquareQ2CompleteRuskeySavageEliminator
