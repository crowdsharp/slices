import ErdosUlamRationalDag.Specs
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith.Frontend
import Mathlib.Tactic.Ring.RingNF

open scoped Classical

namespace ErdosUlamRationalDag.ThreeNoncollinearCentersInjectIntoRatCubeEliminator


theorem three_noncollinear_countable_ok : ErdosUlamRationalDag.Specs.ThreeNoncollinearCentersInjectIntoRatCubeEliminatorSpec := by

  intro p₀ p₁ p₂ S h₀ h₁ h₂ hnoncol hr
  let dist (p : Fin 2 → ℝ) (hp : p ∈ S) (x : S) : ℚ :=
    Classical.choose (hr x x.property p hp)
  have hd (p : Fin 2 → ℝ) (hp : p ∈ S) (x : S) :
      (x.val 0 - p 0)^2 + (x.val 1 - p 1)^2 = (dist p hp x : ℝ)^2 :=
    Classical.choose_spec (hr x x.property p hp)
  refine ⟨fun x => (dist p₀ h₀ x, dist p₁ h₁ x, dist p₂ h₂ x), ?_⟩
  intro x y e
  have e₀ : dist p₀ h₀ x = dist p₀ h₀ y := congrArg Prod.fst e
  have e₁ : dist p₁ h₁ x = dist p₁ h₁ y := congrArg (fun z => z.2.1) e
  have e₂ : dist p₂ h₂ x = dist p₂ h₂ y := congrArg (fun z => z.2.2) e
  have dsEq (p : Fin 2 → ℝ) (hp : p ∈ S) (h : dist p hp x = dist p hp y) :
      (x.val 0 - p 0)^2 + (x.val 1 - p 1)^2 =
      (y.val 0 - p 0)^2 + (y.val 1 - p 1)^2 := by rw [hd p hp x, hd p hp y, h]
  let a := p₁ 0 - p₀ 0
  let b := p₁ 1 - p₀ 1
  let c := p₂ 0 - p₀ 0
  let d := p₂ 1 - p₀ 1
  let dx := x.val 0 - y.val 0
  let dy := x.val 1 - y.val 1
  have ha : a * dx + b * dy = 0 := by
    dsimp [a,b,dx,dy]
    nlinarith only [dsEq p₀ h₀ e₀, dsEq p₁ h₁ e₁]
  have hb : c * dx + d * dy = 0 := by
    dsimp [c,d,dx,dy]
    nlinarith only [dsEq p₀ h₀ e₀, dsEq p₂ h₂ e₂]
  have hdet : a*d-b*c ≠ 0 := hnoncol
  have hdx : (a*d-b*c)*dx = 0 := by
    calc
      _ = d*(a*dx+b*dy)-b*(c*dx+d*dy) := by ring
      _ = 0 := by simp [ha,hb]
  have hdy : (a*d-b*c)*dy = 0 := by
    calc
      _ = a*(c*dx+d*dy)-c*(a*dx+b*dy) := by ring
      _ = 0 := by simp [ha,hb]
  apply Subtype.ext
  funext i
  fin_cases i
  · exact sub_eq_zero.mp ((mul_eq_zero.mp hdx).resolve_left hdet)
  · exact sub_eq_zero.mp ((mul_eq_zero.mp hdy).resolve_left hdet)


end ErdosUlamRationalDag.ThreeNoncollinearCentersInjectIntoRatCubeEliminator
