import ErdosDistinctDistancesDag.Specs
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace ErdosDistinctDistancesDag.FourPointsAtLeastTwoDistancesEliminator

open Specs

private def sqdist (a b : ℝ × ℝ) : ℝ := (a.1 - b.1) ^ 2 + (a.2 - b.2) ^ 2

private theorem sqdist_pos {a b : ℝ × ℝ} (h : a ≠ b) : 0 < sqdist a b := by
  by_contra! he
  have hx : a.1 = b.1 := by
    by_contra h'
    have hxp : 0 < (a.1 - b.1) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr h')
    linarith [show (a.1 - b.1) ^ 2 + (a.2 - b.2) ^ 2 ≤ 0 from he, sq_nonneg (a.2 - b.2)]
  have hy : a.2 = b.2 := by
    by_contra h'
    have hyp : 0 < (a.2 - b.2) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr h')
    linarith [show (a.1 - b.1) ^ 2 + (a.2 - b.2) ^ 2 ≤ 0 from he, sq_nonneg (a.1 - b.1)]
  exact h (Prod.ext hx hy)

private theorem no_four_equidistant (o a b c : ℝ × ℝ) (d : ℝ) (hd : 0 < d)
    (ha : sqdist a o = d) (hb : sqdist b o = d) (hc : sqdist c o = d)
    (hab : sqdist a b = d) (hac : sqdist a c = d) (hbc : sqdist b c = d) : False := by
  let dot (x y : ℝ × ℝ) := (x.1 - o.1) * (y.1 - o.1) + (x.2 - o.2) * (y.2 - o.2)
  have hs (x : ℝ × ℝ) : dot x x = sqdist x o := by dsimp [dot, sqdist]; ring
  have hp (x y : ℝ × ℝ) : 2 * dot x y = sqdist x o + sqdist y o - sqdist x y := by
    dsimp [dot, sqdist]
    ring
  have h1 : dot a b = d / 2 := by linarith [hp a b]
  have h2 : dot a c = d / 2 := by linarith [hp a c]
  have h3 : dot b c = d / 2 := by linarith [hp b c]
  have gram : dot a a * dot b b * dot c c + 2 * dot a b * dot a c * dot b c =
      dot a a * (dot b c)^2 + dot b b * (dot a c)^2 + dot c c * (dot a b)^2 := by
    dsimp [dot]
    ring
  rw [hs a, hs b, hs c, ha, hb, hc, h1, h2, h3] at gram
  nlinarith [pow_pos hd 3]

theorem n_ge4_at_least_2_dist_ok : FourPointsAtLeastTwoDistancesEliminatorSpec := by
  classical
  intro n P hn hP
  change 2 ≤ (P.offDiag.image fun p => sqdist p.1 p.2).card
  by_contra! h
  have hsmall : (P.offDiag.image fun p => sqdist p.1 p.2).card ≤ 1 := by omega
  have h4 : 4 ≤ Fintype.card ↥P := by simpa [hP] using hn
  let f (i : Fin 4) : ℝ × ℝ := ((Fintype.equivFin ↥P).symm (Fin.castLE h4 i)).val
  have hf : Function.Injective f := by
    intro i j hij
    have ht := (Fintype.equivFin ↥P).symm.injective (Subtype.ext hij)
    exact Fin.ext (congrArg (fun k : Fin (Fintype.card ↥P) => k.val) ht)
  have fmem (i : Fin 4) : f i ∈ P := ((Fintype.equivFin ↥P).symm (Fin.castLE h4 i)).property
  have hmem (i j : Fin 4) (hij : i ≠ j) : sqdist (f i) (f j) ∈
      (P.offDiag.image fun p => sqdist p.1 p.2) :=
    Finset.mem_image.mpr ⟨(f i, f j), Finset.mem_offDiag.mpr ⟨fmem i, fmem j, fun hh => hij (hf hh)⟩, rfl⟩
  have hsame (i j : Fin 4) (hij : i ≠ j) : sqdist (f i) (f j) = sqdist (f 1) (f 0) :=
    Finset.card_le_one.mp hsmall _ (hmem i j hij) _ (hmem 1 0 (by decide))
  exact no_four_equidistant (f 0) (f 1) (f 2) (f 3) _
    (sqdist_pos (fun hh => (by decide : (1 : Fin 4) ≠ 0) (hf hh))) rfl
    (hsame 2 0 (by decide)) (hsame 3 0 (by decide)) (hsame 1 2 (by decide))
    (hsame 1 3 (by decide)) (hsame 2 3 (by decide))

#print axioms n_ge4_at_least_2_dist_ok

end ErdosDistinctDistancesDag.FourPointsAtLeastTwoDistancesEliminator
