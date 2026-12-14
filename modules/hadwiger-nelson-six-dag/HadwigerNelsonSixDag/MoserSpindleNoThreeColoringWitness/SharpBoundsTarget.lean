import HadwigerNelsonSixDag.Specs
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.NormNum.Basic
import Mathlib.Tactic.Linarith.Frontend
import Mathlib.Tactic.Ring.RingNF
import Mathlib.Tactic.FinCases

open scoped Classical

namespace HadwigerNelsonSixDag.MoserSpindleNoThreeColoringWitness

private def point (x y : ℝ) : Fin 2 → ℝ := ![x,y]

private noncomputable def diamond : Fin 4 → Fin 2 → ℝ :=
  ![point 0 0,point (Real.sqrt 3/2) (1/2),point (Real.sqrt 3/2) (-1/2),
    point (Real.sqrt 3) 0]

private def distSq (a b : Fin 2 → ℝ) : ℝ :=
  (a 0-b 0)^2+(a 1-b 1)^2

private noncomputable def turn (p : Fin 2 → ℝ) : Fin 2 → ℝ :=
  point ((5*p 0 - Real.sqrt 11*p 1)/6) ((Real.sqrt 11*p 0 + 5*p 1)/6)

private theorem turn_dist (a b : Fin 2 → ℝ) : distSq (turn a) (turn b) = distSq a b := by
  calc
    _ = (25+(Real.sqrt 11)^2)/36 * distSq a b := by
      simp only [distSq,turn,point,Matrix.cons_val_zero,Matrix.cons_val_one]
      ring
    _ = _ := by rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 11)]; ring

private theorem turn_zero : turn (diamond 0) = diamond 0 := by
  ext i
  fin_cases i <;> simp [turn,diamond,point]

private theorem d01 : distSq (diamond 0) (diamond 1) = 1 := by
  have h := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  simp [distSq,diamond,point]
  nlinarith only [h]

private theorem d02 : distSq (diamond 0) (diamond 2) = 1 := by
  have h := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  simp [distSq,diamond,point]
  nlinarith only [h]

private theorem d12 : distSq (diamond 1) (diamond 2) = 1 := by
  norm_num [distSq,diamond,point]

private theorem d13 : distSq (diamond 1) (diamond 3) = 1 := by
  have h := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  simp [distSq,diamond,point]
  nlinarith only [h]

private theorem d23 : distSq (diamond 2) (diamond 3) = 1 := by
  have h := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  simp [distSq,diamond,point]
  nlinarith only [h]

private theorem spindle_edge : distSq (diamond 3) (turn (diamond 3)) = 1 := by
  change distSq (point (Real.sqrt 3) 0) (turn (point (Real.sqrt 3) 0)) = 1
  calc
    _ = (Real.sqrt 3)^2 * (1+(Real.sqrt 11)^2)/36 := by
      simp only [distSq,turn,point,Matrix.cons_val_zero,Matrix.cons_val_one]
      ring
    _ = _ := by
      rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3),
        Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 11)]
      norm_num

private theorem forced : ∀ a b c d : Fin 3,
    a ≠ b → a ≠ c → b ≠ c → b ≠ d → c ≠ d → a = d := by decide

theorem moser_spindle_no_3col_ok : HadwigerNelsonSixDag.Specs.MoserSpindleNoThreeColoringWitnessSpec := by
  let V : Fin 7 → Fin 2 → ℝ := ![diamond 0,diamond 1,diamond 2,diamond 3,
    turn (diamond 1),turn (diamond 2),turn (diamond 3)]
  refine ⟨V,?_⟩
  intro ⟨color,hColor⟩
  have e04 : distSq (V 0) (V 4) = 1 := by
    change distSq (diamond 0) (turn (diamond 1)) = 1
    rw [← turn_zero,turn_dist]
    exact d01
  have e05 : distSq (V 0) (V 5) = 1 := by
    change distSq (diamond 0) (turn (diamond 2)) = 1
    rw [← turn_zero,turn_dist]
    exact d02
  have same03 := forced (color 0) (color 1) (color 2) (color 3)
    (hColor 0 1 d01) (hColor 0 2 d02) (hColor 1 2 d12) (hColor 1 3 d13) (hColor 2 3 d23)
  have same06 := forced (color 0) (color 4) (color 5) (color 6)
    (hColor 0 4 e04) (hColor 0 5 e05)
    (hColor 4 5 ((turn_dist _ _).trans d12))
    (hColor 4 6 ((turn_dist _ _).trans d13))
    (hColor 5 6 ((turn_dist _ _).trans d23))
  exact hColor 3 6 spindle_edge (same03.symm.trans same06)


end HadwigerNelsonSixDag.MoserSpindleNoThreeColoringWitness
