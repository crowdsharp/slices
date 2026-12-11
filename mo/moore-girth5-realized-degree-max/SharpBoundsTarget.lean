import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Finset.Card
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FinCases

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.MooreGirth5RealizedDegreeMaxBound (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : MooreGirth5RealizedDegreeMaxBound (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/mo/moore-girth5-realized-degree-max/ (exclude .lake/) -/


open scoped Classical

namespace SharpBounds

/-- Open-Problem Frontier Constant — Maximum Realized Degree d of a Diameter-2 Moore Graph srg(d² + 1, d, 0, 1) (d ≥ C) (`moore-girth5-realized-degree-max`):
    Largest degree C for which an explicit diameter-2 Moore graph srg(d^2+1, d, 0, 1) is constructed. -/
def MooreGirth5RealizedDegreeMaxBound (C : ℝ) : Prop :=
  ∃ (d : ℕ) (adj : Fin (d ^ 2 + 1) → Fin (d ^ 2 + 1) → Bool),
    2 ≤ d ∧ d ≤ 60 ∧ C ≤ (d : ℝ) ∧
    (∀ u, adj u u = false) ∧
    (∀ u v, adj u v = adj v u) ∧
    (∀ u, (Finset.univ.filter (fun w => adj u w = true)).card = d) ∧
    (∀ u v, u ≠ v → adj u v = true →
      (Finset.univ.filter (fun w => adj u w = true ∧ adj v w = true)).card = 0) ∧
    (∀ u v, u ≠ v → adj u v = false →
      (Finset.univ.filter (fun w => adj u w = true ∧ adj v w = true)).card = 1)

private def mod5AddAdjacent (step i j : ℕ) : Bool :=
  ((i + step) % 5 == j) || ((j + step) % 5 == i)

private def hoffmanSingleton (u v : Fin 50) : Bool :=
  let a := u.val % 5
  let b := v.val % 5
  let p := (u.val / 5) % 5
  let q := (v.val / 5) % 5
  if u.val < 25 then
    if v.val < 25 then (p == q) && mod5AddAdjacent 1 a b
    else ((p*q + a) % 5 == b)
  else if v.val < 25 then ((q*p + b) % 5 == a)
  else (p == q) && mod5AddAdjacent 2 a b

private def verifiedRow (u : Fin 50) : Prop :=
    hoffmanSingleton u u = false ∧
    (Finset.univ.filter (fun w => hoffmanSingleton u w = true)).card = 7 ∧
    ∀ v : Fin 50, hoffmanSingleton u v = hoffmanSingleton v u ∧
      (u ≠ v → (Finset.univ.filter (fun w =>
        hoffmanSingleton u w = true ∧ hoffmanSingleton v w = true)).card =
        if hoffmanSingleton u v then 0 else 1)

private instance (u : Fin 50) : Decidable (verifiedRow u) := by
  unfold verifiedRow
  infer_instance

section
set_option maxRecDepth 4096
private theorem row0 : verifiedRow 0 := by decide
private theorem row1 : verifiedRow 1 := by decide
private theorem row2 : verifiedRow 2 := by decide
private theorem row3 : verifiedRow 3 := by decide
private theorem row4 : verifiedRow 4 := by decide
private theorem row5 : verifiedRow 5 := by decide
private theorem row6 : verifiedRow 6 := by decide
private theorem row7 : verifiedRow 7 := by decide
private theorem row8 : verifiedRow 8 := by decide
private theorem row9 : verifiedRow 9 := by decide
private theorem row10 : verifiedRow 10 := by decide
private theorem row11 : verifiedRow 11 := by decide
private theorem row12 : verifiedRow 12 := by decide
private theorem row13 : verifiedRow 13 := by decide
private theorem row14 : verifiedRow 14 := by decide
private theorem row15 : verifiedRow 15 := by decide
private theorem row16 : verifiedRow 16 := by decide
private theorem row17 : verifiedRow 17 := by decide
private theorem row18 : verifiedRow 18 := by decide
private theorem row19 : verifiedRow 19 := by decide
private theorem row20 : verifiedRow 20 := by decide
private theorem row21 : verifiedRow 21 := by decide
private theorem row22 : verifiedRow 22 := by decide
private theorem row23 : verifiedRow 23 := by decide
private theorem row24 : verifiedRow 24 := by decide
private theorem row25 : verifiedRow 25 := by decide
private theorem row26 : verifiedRow 26 := by decide
private theorem row27 : verifiedRow 27 := by decide
private theorem row28 : verifiedRow 28 := by decide
private theorem row29 : verifiedRow 29 := by decide
private theorem row30 : verifiedRow 30 := by decide
private theorem row31 : verifiedRow 31 := by decide
private theorem row32 : verifiedRow 32 := by decide
private theorem row33 : verifiedRow 33 := by decide
private theorem row34 : verifiedRow 34 := by decide
private theorem row35 : verifiedRow 35 := by decide
private theorem row36 : verifiedRow 36 := by decide
private theorem row37 : verifiedRow 37 := by decide
private theorem row38 : verifiedRow 38 := by decide
private theorem row39 : verifiedRow 39 := by decide
private theorem row40 : verifiedRow 40 := by decide
private theorem row41 : verifiedRow 41 := by decide
private theorem row42 : verifiedRow 42 := by decide
private theorem row43 : verifiedRow 43 := by decide
private theorem row44 : verifiedRow 44 := by decide
private theorem row45 : verifiedRow 45 := by decide
private theorem row46 : verifiedRow 46 := by decide
private theorem row47 : verifiedRow 47 := by decide
private theorem row48 : verifiedRow 48 := by decide
private theorem row49 : verifiedRow 49 := by decide
end

private theorem verifiedRows (u : Fin 50) : verifiedRow u := by
  fin_cases u
  · exact row0
  · exact row1
  · exact row2
  · exact row3
  · exact row4
  · exact row5
  · exact row6
  · exact row7
  · exact row8
  · exact row9
  · exact row10
  · exact row11
  · exact row12
  · exact row13
  · exact row14
  · exact row15
  · exact row16
  · exact row17
  · exact row18
  · exact row19
  · exact row20
  · exact row21
  · exact row22
  · exact row23
  · exact row24
  · exact row25
  · exact row26
  · exact row27
  · exact row28
  · exact row29
  · exact row30
  · exact row31
  · exact row32
  · exact row33
  · exact row34
  · exact row35
  · exact row36
  · exact row37
  · exact row38
  · exact row39
  · exact row40
  · exact row41
  · exact row42
  · exact row43
  · exact row44
  · exact row45
  · exact row46
  · exact row47
  · exact row48
  · exact row49

theorem target_bound : MooreGirth5RealizedDegreeMaxBound (7) := by
  refine ⟨7, hoffmanSingleton, by decide, by decide, le_rfl,
    fun u => (verifiedRows u).1,
    fun u v => ((verifiedRows u).2.2 v).1,
    fun u => (verifiedRows u).2.1, ?_, ?_⟩
  · intro u v hn h
    have hc := ((verifiedRows u).2.2 v).2 hn
    simp only [h, ite_true] at hc
    convert hc using 1
  · intro u v hn h
    have hc := ((verifiedRows u).2.2 v).2 hn
    simp only [h, Bool.false_eq_true, ite_false] at hc
    convert hc using 1

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
