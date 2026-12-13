import ErdosDistinctDistancesDag.Specs
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace ErdosDistinctDistancesDag.CollinearPointSetNMinusOneDistancesEliminator

open Specs

private def sqdist (x y : ℝ × ℝ) : ℝ := (x.1 - y.1) ^ 2 + (x.2 - y.2) ^ 2

private theorem bound_with_coordinates (P : Finset (ℝ × ℝ)) (hP : P.Nonempty)
    (u v : ℝ × ℝ → ℝ) (huv : Function.Injective fun p => (u p, v p))
    (hdist : ∀ x y, sqdist x y = (u x - u y) ^ 2 + (v x - v y) ^ 2)
    (a b c : ℝ) (hb : b ≠ 0) (hline : ∀ p ∈ P, a * u p + b * v p = c) :
    P.card - 1 ≤ (P.offDiag.image fun z => sqdist z.1 z.2).card := by
  classical
  let coord := P.image u
  let left := coord.min' (hP.image u)
  obtain ⟨o, ho, hoe⟩ := Finset.mem_image.mp (Finset.min'_mem coord (hP.image u))
  have hleft (x : ℝ × ℝ) (hx : x ∈ P) : 0 ≤ u x - u o := by
    have hx' : u x ∈ coord := Finset.mem_image_of_mem u hx
    exact sub_nonneg.mpr (hoe.symm ▸ Finset.min'_le coord (u x) hx')
  have scale (x : ℝ × ℝ) (hx : x ∈ P) :
      b ^ 2 * sqdist x o = (a ^ 2 + b ^ 2) * (u x - u o) ^ 2 := by
    have hsub : b * (v x - v o) = -(a * (u x - u o)) := by
      linarith [hline x hx, hline o ho]
    rw [hdist]
    calc
      _ = b ^ 2 * (u x - u o) ^ 2 + (b * (v x - v o)) ^ 2 := by ring
      _ = _ := by rw [hsub]; ring
  have hcoeff : a ^ 2 + b ^ 2 ≠ 0 :=
    ne_of_gt (add_pos_of_nonneg_of_pos (sq_nonneg a) (sq_pos_of_ne_zero hb))
  have hinj : Set.InjOn (fun x => sqdist x o) (↑(P.erase o) : Set (ℝ × ℝ)) := by
    intro x hx y hy hxy
    change sqdist x o = sqdist y o at hxy
    have hxP := Finset.mem_of_mem_erase hx
    have hyP := Finset.mem_of_mem_erase hy
    have hs : (u x - u o)^2 = (u y - u o)^2 := by
      apply mul_left_cancel₀ hcoeff
      rw [← scale x hxP, ← scale y hyP, hxy]
    have hxy₁ : u x = u y := by
      have hd := (sq_eq_sq₀ (hleft x hxP) (hleft y hyP)).mp hs
      linarith
    have hxy₂ : v x = v y := by
      apply mul_left_cancel₀ hb
      have hx' := hline x hxP
      rw [hxy₁] at hx'
      linarith [hline y hyP]
    exact huv (Prod.ext hxy₁ hxy₂)
  calc
    P.card - 1 = (P.erase o).card := (Finset.card_erase_of_mem ho).symm
    _ = ((P.erase o).image fun x => sqdist x o).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ _ := Finset.card_le_card <| by
      intro d hd
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hd
      exact Finset.mem_image.mpr ⟨(x,o), Finset.mem_offDiag.mpr
        ⟨Finset.mem_of_mem_erase hx, ho, Finset.ne_of_mem_erase hx⟩, rfl⟩

theorem collinear_n_minus1_dist_ok : CollinearPointSetNMinusOneDistancesEliminatorSpec := by
  classical
  intro n P a b c hn hP hab hline
  rw [← hP]
  change P.card - 1 ≤ (P.offDiag.image fun z => sqdist z.1 z.2).card
  have hpos : P.Nonempty := Finset.card_pos.mp (by omega)
  rcases hab with ha | hb
  · exact bound_with_coordinates P hpos Prod.snd Prod.fst
      (fun _ _ h => Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h))
      (fun x y => by dsimp [sqdist]; ring) b a c ha
      (fun p hp => by linarith [hline p hp])
  · exact bound_with_coordinates P hpos Prod.fst Prod.snd
      (fun _ _ h => h) (fun _ _ => rfl) a b c hb hline

#print axioms collinear_n_minus1_dist_ok

end ErdosDistinctDistancesDag.CollinearPointSetNMinusOneDistancesEliminator
