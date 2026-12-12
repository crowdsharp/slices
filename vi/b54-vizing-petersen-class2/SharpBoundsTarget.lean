import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

set_option maxHeartbeats 400000

namespace CrowdSharpPetersen

private def edge0match0 (v : Fin 10) : Fin 10 :=
  match v.val with
  | 0 => 1
  | 1 => 0
  | 2 => 6
  | 3 => 8
  | 4 => 5
  | 5 => 4
  | 6 => 2
  | 7 => 9
  | 8 => 3
  | _ => 7

private def edge0match1 (v : Fin 10) : Fin 10 :=
  match v.val with
  | 0 => 1
  | 1 => 0
  | 2 => 6
  | 3 => 8
  | 4 => 7
  | 5 => 9
  | 6 => 2
  | 7 => 4
  | 8 => 3
  | _ => 5

private def edge0match2 (v : Fin 10) : Fin 10 :=
  match v.val with
  | 0 => 1
  | 1 => 0
  | 2 => 6
  | 3 => 8
  | 4 => 9
  | 5 => 7
  | 6 => 2
  | 7 => 5
  | 8 => 3
  | _ => 4

def candidate0 (m : Fin 3) : Fin 10 → Fin 10 :=
  match m.val with
  | 0 => edge0match0
  | 1 => edge0match1
  | _ => edge0match2

theorem classify0 (f : Fin 10 → Fin 10)
    (hInv : Function.Involutive f) (hLoop : ∀ v, f v ≠ v)
    (h01 : f 0 = 1)
    (h26 : f 2 = 6)
    (h38 : f 3 = 8) :
    ∃ m : Fin 3, f = candidate0 m := by
  have h10 : f 1 = 0 := by simpa only [h01] using hInv 0
  have h62 : f 6 = 2 := by simpa only [h26] using hInv 2
  have h83 : f 8 = 3 := by simpa only [h38] using hInv 3
  have hne4_1 : f 4 ≠ 1 := by
    intro he
    have hx := hInv 4
    rw [he, h10] at hx
    exact (by decide : (0:Fin 10) ≠ 4) hx
  have hne4_0 : f 4 ≠ 0 := by
    intro he
    have hx := hInv 4
    rw [he, h01] at hx
    exact (by decide : (1:Fin 10) ≠ 4) hx
  have hne4_6 : f 4 ≠ 6 := by
    intro he
    have hx := hInv 4
    rw [he, h62] at hx
    exact (by decide : (2:Fin 10) ≠ 4) hx
  have hne4_2 : f 4 ≠ 2 := by
    intro he
    have hx := hInv 4
    rw [he, h26] at hx
    exact (by decide : (6:Fin 10) ≠ 4) hx
  have hne4_8 : f 4 ≠ 8 := by
    intro he
    have hx := hInv 4
    rw [he, h83] at hx
    exact (by decide : (3:Fin 10) ≠ 4) hx
  have hne4_3 : f 4 ≠ 3 := by
    intro he
    have hx := hInv 4
    rw [he, h38] at hx
    exact (by decide : (8:Fin 10) ≠ 4) hx
  have hne4_4 := hLoop 4
  have hf : f 4 = 5 ∨ f 4 = 7 ∨ f 4 = 9 := by
    generalize hv : f 4 = v
    fin_cases v <;> simp_all
  rcases hf with h45 | h47 | h49
  · have h54 : f 5 = 4 := by simpa only [h45] using hInv 4
    have hne7_1 : f 7 ≠ 1 := by
      intro he
      have hx := hInv 7
      rw [he, h10] at hx
      exact (by decide : (0:Fin 10) ≠ 7) hx
    have hne7_0 : f 7 ≠ 0 := by
      intro he
      have hx := hInv 7
      rw [he, h01] at hx
      exact (by decide : (1:Fin 10) ≠ 7) hx
    have hne7_6 : f 7 ≠ 6 := by
      intro he
      have hx := hInv 7
      rw [he, h62] at hx
      exact (by decide : (2:Fin 10) ≠ 7) hx
    have hne7_2 : f 7 ≠ 2 := by
      intro he
      have hx := hInv 7
      rw [he, h26] at hx
      exact (by decide : (6:Fin 10) ≠ 7) hx
    have hne7_8 : f 7 ≠ 8 := by
      intro he
      have hx := hInv 7
      rw [he, h83] at hx
      exact (by decide : (3:Fin 10) ≠ 7) hx
    have hne7_3 : f 7 ≠ 3 := by
      intro he
      have hx := hInv 7
      rw [he, h38] at hx
      exact (by decide : (8:Fin 10) ≠ 7) hx
    have hne7_5 : f 7 ≠ 5 := by
      intro he
      have hx := hInv 7
      rw [he, h54] at hx
      exact (by decide : (4:Fin 10) ≠ 7) hx
    have hne7_4 : f 7 ≠ 4 := by
      intro he
      have hx := hInv 7
      rw [he, h45] at hx
      exact (by decide : (5:Fin 10) ≠ 7) hx
    have hne7_7 := hLoop 7
    have h79 : f 7 = 9 := by
      generalize hv : f 7 = t
      fin_cases t <;> simp_all
    have h97 : f 9 = 7 := by simpa only [h79] using hInv 7
    refine ⟨0,funext (fun i => ?_)⟩
    fin_cases i
    · exact h01
    · exact h10
    · exact h26
    · exact h38
    · exact h45
    · exact h54
    · exact h62
    · exact h79
    · exact h83
    · exact h97
  · have h74 : f 7 = 4 := by simpa only [h47] using hInv 4
    have hne5_1 : f 5 ≠ 1 := by
      intro he
      have hx := hInv 5
      rw [he, h10] at hx
      exact (by decide : (0:Fin 10) ≠ 5) hx
    have hne5_0 : f 5 ≠ 0 := by
      intro he
      have hx := hInv 5
      rw [he, h01] at hx
      exact (by decide : (1:Fin 10) ≠ 5) hx
    have hne5_6 : f 5 ≠ 6 := by
      intro he
      have hx := hInv 5
      rw [he, h62] at hx
      exact (by decide : (2:Fin 10) ≠ 5) hx
    have hne5_2 : f 5 ≠ 2 := by
      intro he
      have hx := hInv 5
      rw [he, h26] at hx
      exact (by decide : (6:Fin 10) ≠ 5) hx
    have hne5_8 : f 5 ≠ 8 := by
      intro he
      have hx := hInv 5
      rw [he, h83] at hx
      exact (by decide : (3:Fin 10) ≠ 5) hx
    have hne5_3 : f 5 ≠ 3 := by
      intro he
      have hx := hInv 5
      rw [he, h38] at hx
      exact (by decide : (8:Fin 10) ≠ 5) hx
    have hne5_7 : f 5 ≠ 7 := by
      intro he
      have hx := hInv 5
      rw [he, h74] at hx
      exact (by decide : (4:Fin 10) ≠ 5) hx
    have hne5_4 : f 5 ≠ 4 := by
      intro he
      have hx := hInv 5
      rw [he, h47] at hx
      exact (by decide : (7:Fin 10) ≠ 5) hx
    have hne5_5 := hLoop 5
    have h59 : f 5 = 9 := by
      generalize hv : f 5 = t
      fin_cases t <;> simp_all
    have h95 : f 9 = 5 := by simpa only [h59] using hInv 5
    refine ⟨1,funext (fun i => ?_)⟩
    fin_cases i
    · exact h01
    · exact h10
    · exact h26
    · exact h38
    · exact h47
    · exact h59
    · exact h62
    · exact h74
    · exact h83
    · exact h95
  · have h94 : f 9 = 4 := by simpa only [h49] using hInv 4
    have hne5_1 : f 5 ≠ 1 := by
      intro he
      have hx := hInv 5
      rw [he, h10] at hx
      exact (by decide : (0:Fin 10) ≠ 5) hx
    have hne5_0 : f 5 ≠ 0 := by
      intro he
      have hx := hInv 5
      rw [he, h01] at hx
      exact (by decide : (1:Fin 10) ≠ 5) hx
    have hne5_6 : f 5 ≠ 6 := by
      intro he
      have hx := hInv 5
      rw [he, h62] at hx
      exact (by decide : (2:Fin 10) ≠ 5) hx
    have hne5_2 : f 5 ≠ 2 := by
      intro he
      have hx := hInv 5
      rw [he, h26] at hx
      exact (by decide : (6:Fin 10) ≠ 5) hx
    have hne5_8 : f 5 ≠ 8 := by
      intro he
      have hx := hInv 5
      rw [he, h83] at hx
      exact (by decide : (3:Fin 10) ≠ 5) hx
    have hne5_3 : f 5 ≠ 3 := by
      intro he
      have hx := hInv 5
      rw [he, h38] at hx
      exact (by decide : (8:Fin 10) ≠ 5) hx
    have hne5_9 : f 5 ≠ 9 := by
      intro he
      have hx := hInv 5
      rw [he, h94] at hx
      exact (by decide : (4:Fin 10) ≠ 5) hx
    have hne5_4 : f 5 ≠ 4 := by
      intro he
      have hx := hInv 5
      rw [he, h49] at hx
      exact (by decide : (9:Fin 10) ≠ 5) hx
    have hne5_5 := hLoop 5
    have h57 : f 5 = 7 := by
      generalize hv : f 5 = t
      fin_cases t <;> simp_all
    have h75 : f 7 = 5 := by simpa only [h57] using hInv 5
    refine ⟨2,funext (fun i => ?_)⟩
    fin_cases i
    · exact h01
    · exact h10
    · exact h26
    · exact h38
    · exact h49
    · exact h57
    · exact h62
    · exact h75
    · exact h83
    · exact h94

private def edge1match0 (v : Fin 10) : Fin 10 :=
  match v.val with
  | 0 => 2
  | 1 => 4
  | 2 => 0
  | 3 => 9
  | 4 => 1
  | 5 => 6
  | 6 => 5
  | 7 => 8
  | 8 => 7
  | _ => 3

private def edge1match1 (v : Fin 10) : Fin 10 :=
  match v.val with
  | 0 => 2
  | 1 => 4
  | 2 => 0
  | 3 => 9
  | 4 => 1
  | 5 => 7
  | 6 => 8
  | 7 => 5
  | 8 => 6
  | _ => 3

private def edge1match2 (v : Fin 10) : Fin 10 :=
  match v.val with
  | 0 => 2
  | 1 => 4
  | 2 => 0
  | 3 => 9
  | 4 => 1
  | 5 => 8
  | 6 => 7
  | 7 => 6
  | 8 => 5
  | _ => 3

def candidate1 (m : Fin 3) : Fin 10 → Fin 10 :=
  match m.val with
  | 0 => edge1match0
  | 1 => edge1match1
  | _ => edge1match2

theorem classify1 (f : Fin 10 → Fin 10)
    (hInv : Function.Involutive f) (hLoop : ∀ v, f v ≠ v)
    (h02 : f 0 = 2)
    (h14 : f 1 = 4)
    (h39 : f 3 = 9) :
    ∃ m : Fin 3, f = candidate1 m := by
  have h20 : f 2 = 0 := by simpa only [h02] using hInv 0
  have h41 : f 4 = 1 := by simpa only [h14] using hInv 1
  have h93 : f 9 = 3 := by simpa only [h39] using hInv 3
  have hne5_2 : f 5 ≠ 2 := by
    intro he
    have hx := hInv 5
    rw [he, h20] at hx
    exact (by decide : (0:Fin 10) ≠ 5) hx
  have hne5_0 : f 5 ≠ 0 := by
    intro he
    have hx := hInv 5
    rw [he, h02] at hx
    exact (by decide : (2:Fin 10) ≠ 5) hx
  have hne5_4 : f 5 ≠ 4 := by
    intro he
    have hx := hInv 5
    rw [he, h41] at hx
    exact (by decide : (1:Fin 10) ≠ 5) hx
  have hne5_1 : f 5 ≠ 1 := by
    intro he
    have hx := hInv 5
    rw [he, h14] at hx
    exact (by decide : (4:Fin 10) ≠ 5) hx
  have hne5_9 : f 5 ≠ 9 := by
    intro he
    have hx := hInv 5
    rw [he, h93] at hx
    exact (by decide : (3:Fin 10) ≠ 5) hx
  have hne5_3 : f 5 ≠ 3 := by
    intro he
    have hx := hInv 5
    rw [he, h39] at hx
    exact (by decide : (9:Fin 10) ≠ 5) hx
  have hne5_5 := hLoop 5
  have hf : f 5 = 6 ∨ f 5 = 7 ∨ f 5 = 8 := by
    generalize hv : f 5 = v
    fin_cases v <;> simp_all
  rcases hf with h56 | h57 | h58
  · have h65 : f 6 = 5 := by simpa only [h56] using hInv 5
    have hne7_2 : f 7 ≠ 2 := by
      intro he
      have hx := hInv 7
      rw [he, h20] at hx
      exact (by decide : (0:Fin 10) ≠ 7) hx
    have hne7_0 : f 7 ≠ 0 := by
      intro he
      have hx := hInv 7
      rw [he, h02] at hx
      exact (by decide : (2:Fin 10) ≠ 7) hx
    have hne7_4 : f 7 ≠ 4 := by
      intro he
      have hx := hInv 7
      rw [he, h41] at hx
      exact (by decide : (1:Fin 10) ≠ 7) hx
    have hne7_1 : f 7 ≠ 1 := by
      intro he
      have hx := hInv 7
      rw [he, h14] at hx
      exact (by decide : (4:Fin 10) ≠ 7) hx
    have hne7_9 : f 7 ≠ 9 := by
      intro he
      have hx := hInv 7
      rw [he, h93] at hx
      exact (by decide : (3:Fin 10) ≠ 7) hx
    have hne7_3 : f 7 ≠ 3 := by
      intro he
      have hx := hInv 7
      rw [he, h39] at hx
      exact (by decide : (9:Fin 10) ≠ 7) hx
    have hne7_6 : f 7 ≠ 6 := by
      intro he
      have hx := hInv 7
      rw [he, h65] at hx
      exact (by decide : (5:Fin 10) ≠ 7) hx
    have hne7_5 : f 7 ≠ 5 := by
      intro he
      have hx := hInv 7
      rw [he, h56] at hx
      exact (by decide : (6:Fin 10) ≠ 7) hx
    have hne7_7 := hLoop 7
    have h78 : f 7 = 8 := by
      generalize hv : f 7 = t
      fin_cases t <;> simp_all
    have h87 : f 8 = 7 := by simpa only [h78] using hInv 7
    refine ⟨0,funext (fun i => ?_)⟩
    fin_cases i
    · exact h02
    · exact h14
    · exact h20
    · exact h39
    · exact h41
    · exact h56
    · exact h65
    · exact h78
    · exact h87
    · exact h93
  · have h75 : f 7 = 5 := by simpa only [h57] using hInv 5
    have hne6_2 : f 6 ≠ 2 := by
      intro he
      have hx := hInv 6
      rw [he, h20] at hx
      exact (by decide : (0:Fin 10) ≠ 6) hx
    have hne6_0 : f 6 ≠ 0 := by
      intro he
      have hx := hInv 6
      rw [he, h02] at hx
      exact (by decide : (2:Fin 10) ≠ 6) hx
    have hne6_4 : f 6 ≠ 4 := by
      intro he
      have hx := hInv 6
      rw [he, h41] at hx
      exact (by decide : (1:Fin 10) ≠ 6) hx
    have hne6_1 : f 6 ≠ 1 := by
      intro he
      have hx := hInv 6
      rw [he, h14] at hx
      exact (by decide : (4:Fin 10) ≠ 6) hx
    have hne6_9 : f 6 ≠ 9 := by
      intro he
      have hx := hInv 6
      rw [he, h93] at hx
      exact (by decide : (3:Fin 10) ≠ 6) hx
    have hne6_3 : f 6 ≠ 3 := by
      intro he
      have hx := hInv 6
      rw [he, h39] at hx
      exact (by decide : (9:Fin 10) ≠ 6) hx
    have hne6_7 : f 6 ≠ 7 := by
      intro he
      have hx := hInv 6
      rw [he, h75] at hx
      exact (by decide : (5:Fin 10) ≠ 6) hx
    have hne6_5 : f 6 ≠ 5 := by
      intro he
      have hx := hInv 6
      rw [he, h57] at hx
      exact (by decide : (7:Fin 10) ≠ 6) hx
    have hne6_6 := hLoop 6
    have h68 : f 6 = 8 := by
      generalize hv : f 6 = t
      fin_cases t <;> simp_all
    have h86 : f 8 = 6 := by simpa only [h68] using hInv 6
    refine ⟨1,funext (fun i => ?_)⟩
    fin_cases i
    · exact h02
    · exact h14
    · exact h20
    · exact h39
    · exact h41
    · exact h57
    · exact h68
    · exact h75
    · exact h86
    · exact h93
  · have h85 : f 8 = 5 := by simpa only [h58] using hInv 5
    have hne6_2 : f 6 ≠ 2 := by
      intro he
      have hx := hInv 6
      rw [he, h20] at hx
      exact (by decide : (0:Fin 10) ≠ 6) hx
    have hne6_0 : f 6 ≠ 0 := by
      intro he
      have hx := hInv 6
      rw [he, h02] at hx
      exact (by decide : (2:Fin 10) ≠ 6) hx
    have hne6_4 : f 6 ≠ 4 := by
      intro he
      have hx := hInv 6
      rw [he, h41] at hx
      exact (by decide : (1:Fin 10) ≠ 6) hx
    have hne6_1 : f 6 ≠ 1 := by
      intro he
      have hx := hInv 6
      rw [he, h14] at hx
      exact (by decide : (4:Fin 10) ≠ 6) hx
    have hne6_9 : f 6 ≠ 9 := by
      intro he
      have hx := hInv 6
      rw [he, h93] at hx
      exact (by decide : (3:Fin 10) ≠ 6) hx
    have hne6_3 : f 6 ≠ 3 := by
      intro he
      have hx := hInv 6
      rw [he, h39] at hx
      exact (by decide : (9:Fin 10) ≠ 6) hx
    have hne6_8 : f 6 ≠ 8 := by
      intro he
      have hx := hInv 6
      rw [he, h85] at hx
      exact (by decide : (5:Fin 10) ≠ 6) hx
    have hne6_5 : f 6 ≠ 5 := by
      intro he
      have hx := hInv 6
      rw [he, h58] at hx
      exact (by decide : (8:Fin 10) ≠ 6) hx
    have hne6_6 := hLoop 6
    have h67 : f 6 = 7 := by
      generalize hv : f 6 = t
      fin_cases t <;> simp_all
    have h76 : f 7 = 6 := by simpa only [h67] using hInv 6
    refine ⟨2,funext (fun i => ?_)⟩
    fin_cases i
    · exact h02
    · exact h14
    · exact h20
    · exact h39
    · exact h41
    · exact h58
    · exact h67
    · exact h76
    · exact h85
    · exact h93

private def edge2match0 (v : Fin 10) : Fin 10 :=
  match v.val with
  | 0 => 3
  | 1 => 5
  | 2 => 7
  | 3 => 0
  | 4 => 6
  | 5 => 1
  | 6 => 4
  | 7 => 2
  | 8 => 9
  | _ => 8

private def edge2match1 (v : Fin 10) : Fin 10 :=
  match v.val with
  | 0 => 3
  | 1 => 5
  | 2 => 7
  | 3 => 0
  | 4 => 8
  | 5 => 1
  | 6 => 9
  | 7 => 2
  | 8 => 4
  | _ => 6

private def edge2match2 (v : Fin 10) : Fin 10 :=
  match v.val with
  | 0 => 3
  | 1 => 5
  | 2 => 7
  | 3 => 0
  | 4 => 9
  | 5 => 1
  | 6 => 8
  | 7 => 2
  | 8 => 6
  | _ => 4

def candidate2 (m : Fin 3) : Fin 10 → Fin 10 :=
  match m.val with
  | 0 => edge2match0
  | 1 => edge2match1
  | _ => edge2match2

theorem classify2 (f : Fin 10 → Fin 10)
    (hInv : Function.Involutive f) (hLoop : ∀ v, f v ≠ v)
    (h03 : f 0 = 3)
    (h15 : f 1 = 5)
    (h27 : f 2 = 7) :
    ∃ m : Fin 3, f = candidate2 m := by
  have h30 : f 3 = 0 := by simpa only [h03] using hInv 0
  have h51 : f 5 = 1 := by simpa only [h15] using hInv 1
  have h72 : f 7 = 2 := by simpa only [h27] using hInv 2
  have hne4_3 : f 4 ≠ 3 := by
    intro he
    have hx := hInv 4
    rw [he, h30] at hx
    exact (by decide : (0:Fin 10) ≠ 4) hx
  have hne4_0 : f 4 ≠ 0 := by
    intro he
    have hx := hInv 4
    rw [he, h03] at hx
    exact (by decide : (3:Fin 10) ≠ 4) hx
  have hne4_5 : f 4 ≠ 5 := by
    intro he
    have hx := hInv 4
    rw [he, h51] at hx
    exact (by decide : (1:Fin 10) ≠ 4) hx
  have hne4_1 : f 4 ≠ 1 := by
    intro he
    have hx := hInv 4
    rw [he, h15] at hx
    exact (by decide : (5:Fin 10) ≠ 4) hx
  have hne4_7 : f 4 ≠ 7 := by
    intro he
    have hx := hInv 4
    rw [he, h72] at hx
    exact (by decide : (2:Fin 10) ≠ 4) hx
  have hne4_2 : f 4 ≠ 2 := by
    intro he
    have hx := hInv 4
    rw [he, h27] at hx
    exact (by decide : (7:Fin 10) ≠ 4) hx
  have hne4_4 := hLoop 4
  have hf : f 4 = 6 ∨ f 4 = 8 ∨ f 4 = 9 := by
    generalize hv : f 4 = v
    fin_cases v <;> simp_all
  rcases hf with h46 | h48 | h49
  · have h64 : f 6 = 4 := by simpa only [h46] using hInv 4
    have hne8_3 : f 8 ≠ 3 := by
      intro he
      have hx := hInv 8
      rw [he, h30] at hx
      exact (by decide : (0:Fin 10) ≠ 8) hx
    have hne8_0 : f 8 ≠ 0 := by
      intro he
      have hx := hInv 8
      rw [he, h03] at hx
      exact (by decide : (3:Fin 10) ≠ 8) hx
    have hne8_5 : f 8 ≠ 5 := by
      intro he
      have hx := hInv 8
      rw [he, h51] at hx
      exact (by decide : (1:Fin 10) ≠ 8) hx
    have hne8_1 : f 8 ≠ 1 := by
      intro he
      have hx := hInv 8
      rw [he, h15] at hx
      exact (by decide : (5:Fin 10) ≠ 8) hx
    have hne8_7 : f 8 ≠ 7 := by
      intro he
      have hx := hInv 8
      rw [he, h72] at hx
      exact (by decide : (2:Fin 10) ≠ 8) hx
    have hne8_2 : f 8 ≠ 2 := by
      intro he
      have hx := hInv 8
      rw [he, h27] at hx
      exact (by decide : (7:Fin 10) ≠ 8) hx
    have hne8_6 : f 8 ≠ 6 := by
      intro he
      have hx := hInv 8
      rw [he, h64] at hx
      exact (by decide : (4:Fin 10) ≠ 8) hx
    have hne8_4 : f 8 ≠ 4 := by
      intro he
      have hx := hInv 8
      rw [he, h46] at hx
      exact (by decide : (6:Fin 10) ≠ 8) hx
    have hne8_8 := hLoop 8
    have h89 : f 8 = 9 := by
      generalize hv : f 8 = t
      fin_cases t <;> simp_all
    have h98 : f 9 = 8 := by simpa only [h89] using hInv 8
    refine ⟨0,funext (fun i => ?_)⟩
    fin_cases i
    · exact h03
    · exact h15
    · exact h27
    · exact h30
    · exact h46
    · exact h51
    · exact h64
    · exact h72
    · exact h89
    · exact h98
  · have h84 : f 8 = 4 := by simpa only [h48] using hInv 4
    have hne6_3 : f 6 ≠ 3 := by
      intro he
      have hx := hInv 6
      rw [he, h30] at hx
      exact (by decide : (0:Fin 10) ≠ 6) hx
    have hne6_0 : f 6 ≠ 0 := by
      intro he
      have hx := hInv 6
      rw [he, h03] at hx
      exact (by decide : (3:Fin 10) ≠ 6) hx
    have hne6_5 : f 6 ≠ 5 := by
      intro he
      have hx := hInv 6
      rw [he, h51] at hx
      exact (by decide : (1:Fin 10) ≠ 6) hx
    have hne6_1 : f 6 ≠ 1 := by
      intro he
      have hx := hInv 6
      rw [he, h15] at hx
      exact (by decide : (5:Fin 10) ≠ 6) hx
    have hne6_7 : f 6 ≠ 7 := by
      intro he
      have hx := hInv 6
      rw [he, h72] at hx
      exact (by decide : (2:Fin 10) ≠ 6) hx
    have hne6_2 : f 6 ≠ 2 := by
      intro he
      have hx := hInv 6
      rw [he, h27] at hx
      exact (by decide : (7:Fin 10) ≠ 6) hx
    have hne6_8 : f 6 ≠ 8 := by
      intro he
      have hx := hInv 6
      rw [he, h84] at hx
      exact (by decide : (4:Fin 10) ≠ 6) hx
    have hne6_4 : f 6 ≠ 4 := by
      intro he
      have hx := hInv 6
      rw [he, h48] at hx
      exact (by decide : (8:Fin 10) ≠ 6) hx
    have hne6_6 := hLoop 6
    have h69 : f 6 = 9 := by
      generalize hv : f 6 = t
      fin_cases t <;> simp_all
    have h96 : f 9 = 6 := by simpa only [h69] using hInv 6
    refine ⟨1,funext (fun i => ?_)⟩
    fin_cases i
    · exact h03
    · exact h15
    · exact h27
    · exact h30
    · exact h48
    · exact h51
    · exact h69
    · exact h72
    · exact h84
    · exact h96
  · have h94 : f 9 = 4 := by simpa only [h49] using hInv 4
    have hne6_3 : f 6 ≠ 3 := by
      intro he
      have hx := hInv 6
      rw [he, h30] at hx
      exact (by decide : (0:Fin 10) ≠ 6) hx
    have hne6_0 : f 6 ≠ 0 := by
      intro he
      have hx := hInv 6
      rw [he, h03] at hx
      exact (by decide : (3:Fin 10) ≠ 6) hx
    have hne6_5 : f 6 ≠ 5 := by
      intro he
      have hx := hInv 6
      rw [he, h51] at hx
      exact (by decide : (1:Fin 10) ≠ 6) hx
    have hne6_1 : f 6 ≠ 1 := by
      intro he
      have hx := hInv 6
      rw [he, h15] at hx
      exact (by decide : (5:Fin 10) ≠ 6) hx
    have hne6_7 : f 6 ≠ 7 := by
      intro he
      have hx := hInv 6
      rw [he, h72] at hx
      exact (by decide : (2:Fin 10) ≠ 6) hx
    have hne6_2 : f 6 ≠ 2 := by
      intro he
      have hx := hInv 6
      rw [he, h27] at hx
      exact (by decide : (7:Fin 10) ≠ 6) hx
    have hne6_9 : f 6 ≠ 9 := by
      intro he
      have hx := hInv 6
      rw [he, h94] at hx
      exact (by decide : (4:Fin 10) ≠ 6) hx
    have hne6_4 : f 6 ≠ 4 := by
      intro he
      have hx := hInv 6
      rw [he, h49] at hx
      exact (by decide : (9:Fin 10) ≠ 6) hx
    have hne6_6 := hLoop 6
    have h68 : f 6 = 8 := by
      generalize hv : f 6 = t
      fin_cases t <;> simp_all
    have h86 : f 8 = 6 := by simpa only [h68] using hInv 6
    refine ⟨2,funext (fun i => ?_)⟩
    fin_cases i
    · exact h03
    · exact h15
    · exact h27
    · exact h30
    · exact h49
    · exact h51
    · exact h68
    · exact h72
    · exact h86
    · exact h94

set_option linter.unusedVariables false in
private theorem conflict_000 (f : Fin 3 → Fin 10 → Fin 10)
    (hDistinct : ∀ {k l : Fin 3}, k ≠ l → ∀ v, f k v ≠ f l v)
    (hTriangle : ∀ {u v w : Fin 10}, u ≠ v → v ≠ w → w ≠ u →
      ∀ i j k : Fin 3, f i u = v → f j v = w → f k w = u → False)
    (hSquare : ∀ {u v w x : Fin 10}, u ≠ w → v ≠ x →
      ∀ i j k l : Fin 3, f i u = v → f j v = w → f k w = x → f l x = u → False)
    (hm0 : f 0 = candidate0 0) (hm1 : f 1 = candidate1 0) (hm2 : f 2 = candidate2 0) :
    False := by
  exact hTriangle (u := 1) (v := 4) (w := 5)
      (by decide) (by decide) (by decide) 1 0 2
      (congrFun hm1 _ |>.trans rfl) (congrFun hm0 _ |>.trans rfl) (congrFun hm2 _ |>.trans rfl)

set_option linter.unusedVariables false in
private theorem conflict_001 (f : Fin 3 → Fin 10 → Fin 10)
    (hDistinct : ∀ {k l : Fin 3}, k ≠ l → ∀ v, f k v ≠ f l v)
    (hTriangle : ∀ {u v w : Fin 10}, u ≠ v → v ≠ w → w ≠ u →
      ∀ i j k : Fin 3, f i u = v → f j v = w → f k w = u → False)
    (hSquare : ∀ {u v w x : Fin 10}, u ≠ w → v ≠ x →
      ∀ i j k l : Fin 3, f i u = v → f j v = w → f k w = x → f l x = u → False)
    (hm0 : f 0 = candidate0 0) (hm1 : f 1 = candidate1 0) (hm2 : f 2 = candidate2 1) :
    False := by
  exact hTriangle (u := 1) (v := 4) (w := 5)
      (by decide) (by decide) (by decide) 1 0 2
      (congrFun hm1 _ |>.trans rfl) (congrFun hm0 _ |>.trans rfl) (congrFun hm2 _ |>.trans rfl)

set_option linter.unusedVariables false in
private theorem conflict_002 (f : Fin 3 → Fin 10 → Fin 10)
    (hDistinct : ∀ {k l : Fin 3}, k ≠ l → ∀ v, f k v ≠ f l v)
    (hTriangle : ∀ {u v w : Fin 10}, u ≠ v → v ≠ w → w ≠ u →
      ∀ i j k : Fin 3, f i u = v → f j v = w → f k w = u → False)
    (hSquare : ∀ {u v w x : Fin 10}, u ≠ w → v ≠ x →
      ∀ i j k l : Fin 3, f i u = v → f j v = w → f k w = x → f l x = u → False)
    (hm0 : f 0 = candidate0 0) (hm1 : f 1 = candidate1 0) (hm2 : f 2 = candidate2 2) :
    False := by
  exact hTriangle (u := 1) (v := 4) (w := 5)
      (by decide) (by decide) (by decide) 1 0 2
      (congrFun hm1 _ |>.trans rfl) (congrFun hm0 _ |>.trans rfl) (congrFun hm2 _ |>.trans rfl)

set_option linter.unusedVariables false in
private theorem conflict_010 (f : Fin 3 → Fin 10 → Fin 10)
    (hDistinct : ∀ {k l : Fin 3}, k ≠ l → ∀ v, f k v ≠ f l v)
    (hTriangle : ∀ {u v w : Fin 10}, u ≠ v → v ≠ w → w ≠ u →
      ∀ i j k : Fin 3, f i u = v → f j v = w → f k w = u → False)
    (hSquare : ∀ {u v w x : Fin 10}, u ≠ w → v ≠ x →
      ∀ i j k l : Fin 3, f i u = v → f j v = w → f k w = x → f l x = u → False)
    (hm0 : f 0 = candidate0 0) (hm1 : f 1 = candidate1 1) (hm2 : f 2 = candidate2 0) :
    False := by
  exact hTriangle (u := 1) (v := 4) (w := 5)
      (by decide) (by decide) (by decide) 1 0 2
      (congrFun hm1 _ |>.trans rfl) (congrFun hm0 _ |>.trans rfl) (congrFun hm2 _ |>.trans rfl)

set_option linter.unusedVariables false in
private theorem conflict_011 (f : Fin 3 → Fin 10 → Fin 10)
    (hDistinct : ∀ {k l : Fin 3}, k ≠ l → ∀ v, f k v ≠ f l v)
    (hTriangle : ∀ {u v w : Fin 10}, u ≠ v → v ≠ w → w ≠ u →
      ∀ i j k : Fin 3, f i u = v → f j v = w → f k w = u → False)
    (hSquare : ∀ {u v w x : Fin 10}, u ≠ w → v ≠ x →
      ∀ i j k l : Fin 3, f i u = v → f j v = w → f k w = x → f l x = u → False)
    (hm0 : f 0 = candidate0 0) (hm1 : f 1 = candidate1 1) (hm2 : f 2 = candidate2 1) :
    False := by
  exact hTriangle (u := 1) (v := 4) (w := 5)
      (by decide) (by decide) (by decide) 1 0 2
      (congrFun hm1 _ |>.trans rfl) (congrFun hm0 _ |>.trans rfl) (congrFun hm2 _ |>.trans rfl)

set_option linter.unusedVariables false in
private theorem conflict_012 (f : Fin 3 → Fin 10 → Fin 10)
    (hDistinct : ∀ {k l : Fin 3}, k ≠ l → ∀ v, f k v ≠ f l v)
    (hTriangle : ∀ {u v w : Fin 10}, u ≠ v → v ≠ w → w ≠ u →
      ∀ i j k : Fin 3, f i u = v → f j v = w → f k w = u → False)
    (hSquare : ∀ {u v w x : Fin 10}, u ≠ w → v ≠ x →
      ∀ i j k l : Fin 3, f i u = v → f j v = w → f k w = x → f l x = u → False)
    (hm0 : f 0 = candidate0 0) (hm1 : f 1 = candidate1 1) (hm2 : f 2 = candidate2 2) :
    False := by
  exact hDistinct (by decide : (1:Fin 3) ≠ 2) 6
      (by rw [hm1,hm2]; rfl)

set_option linter.unusedVariables false in
private theorem conflict_020 (f : Fin 3 → Fin 10 → Fin 10)
    (hDistinct : ∀ {k l : Fin 3}, k ≠ l → ∀ v, f k v ≠ f l v)
    (hTriangle : ∀ {u v w : Fin 10}, u ≠ v → v ≠ w → w ≠ u →
      ∀ i j k : Fin 3, f i u = v → f j v = w → f k w = u → False)
    (hSquare : ∀ {u v w x : Fin 10}, u ≠ w → v ≠ x →
      ∀ i j k l : Fin 3, f i u = v → f j v = w → f k w = x → f l x = u → False)
    (hm0 : f 0 = candidate0 0) (hm1 : f 1 = candidate1 2) (hm2 : f 2 = candidate2 0) :
    False := by
  exact hTriangle (u := 1) (v := 4) (w := 5)
      (by decide) (by decide) (by decide) 1 0 2
      (congrFun hm1 _ |>.trans rfl) (congrFun hm0 _ |>.trans rfl) (congrFun hm2 _ |>.trans rfl)

set_option linter.unusedVariables false in
private theorem conflict_021 (f : Fin 3 → Fin 10 → Fin 10)
    (hDistinct : ∀ {k l : Fin 3}, k ≠ l → ∀ v, f k v ≠ f l v)
    (hTriangle : ∀ {u v w : Fin 10}, u ≠ v → v ≠ w → w ≠ u →
      ∀ i j k : Fin 3, f i u = v → f j v = w → f k w = u → False)
    (hSquare : ∀ {u v w x : Fin 10}, u ≠ w → v ≠ x →
      ∀ i j k l : Fin 3, f i u = v → f j v = w → f k w = x → f l x = u → False)
    (hm0 : f 0 = candidate0 0) (hm1 : f 1 = candidate1 2) (hm2 : f 2 = candidate2 1) :
    False := by
  exact hTriangle (u := 1) (v := 4) (w := 5)
      (by decide) (by decide) (by decide) 1 0 2
      (congrFun hm1 _ |>.trans rfl) (congrFun hm0 _ |>.trans rfl) (congrFun hm2 _ |>.trans rfl)

set_option linter.unusedVariables false in
private theorem conflict_022 (f : Fin 3 → Fin 10 → Fin 10)
    (hDistinct : ∀ {k l : Fin 3}, k ≠ l → ∀ v, f k v ≠ f l v)
    (hTriangle : ∀ {u v w : Fin 10}, u ≠ v → v ≠ w → w ≠ u →
      ∀ i j k : Fin 3, f i u = v → f j v = w → f k w = u → False)
    (hSquare : ∀ {u v w x : Fin 10}, u ≠ w → v ≠ x →
      ∀ i j k l : Fin 3, f i u = v → f j v = w → f k w = x → f l x = u → False)
    (hm0 : f 0 = candidate0 0) (hm1 : f 1 = candidate1 2) (hm2 : f 2 = candidate2 2) :
    False := by
  exact hTriangle (u := 1) (v := 4) (w := 5)
      (by decide) (by decide) (by decide) 1 0 2
      (congrFun hm1 _ |>.trans rfl) (congrFun hm0 _ |>.trans rfl) (congrFun hm2 _ |>.trans rfl)

set_option linter.unusedVariables false in
private theorem conflict_100 (f : Fin 3 → Fin 10 → Fin 10)
    (hDistinct : ∀ {k l : Fin 3}, k ≠ l → ∀ v, f k v ≠ f l v)
    (hTriangle : ∀ {u v w : Fin 10}, u ≠ v → v ≠ w → w ≠ u →
      ∀ i j k : Fin 3, f i u = v → f j v = w → f k w = u → False)
    (hSquare : ∀ {u v w x : Fin 10}, u ≠ w → v ≠ x →
      ∀ i j k l : Fin 3, f i u = v → f j v = w → f k w = x → f l x = u → False)
    (hm0 : f 0 = candidate0 1) (hm1 : f 1 = candidate1 0) (hm2 : f 2 = candidate2 0) :
    False := by
  exact hTriangle (u := 3) (v := 8) (w := 9)
      (by decide) (by decide) (by decide) 0 2 1
      (congrFun hm0 _ |>.trans rfl) (congrFun hm2 _ |>.trans rfl) (congrFun hm1 _ |>.trans rfl)

set_option linter.unusedVariables false in
private theorem conflict_101 (f : Fin 3 → Fin 10 → Fin 10)
    (hDistinct : ∀ {k l : Fin 3}, k ≠ l → ∀ v, f k v ≠ f l v)
    (hTriangle : ∀ {u v w : Fin 10}, u ≠ v → v ≠ w → w ≠ u →
      ∀ i j k : Fin 3, f i u = v → f j v = w → f k w = u → False)
    (hSquare : ∀ {u v w x : Fin 10}, u ≠ w → v ≠ x →
      ∀ i j k l : Fin 3, f i u = v → f j v = w → f k w = x → f l x = u → False)
    (hm0 : f 0 = candidate0 1) (hm1 : f 1 = candidate1 0) (hm2 : f 2 = candidate2 1) :
    False := by
  exact hTriangle (u := 4) (v := 7) (w := 8)
      (by decide) (by decide) (by decide) 0 1 2
      (congrFun hm0 _ |>.trans rfl) (congrFun hm1 _ |>.trans rfl) (congrFun hm2 _ |>.trans rfl)

set_option linter.unusedVariables false in
private theorem conflict_102 (f : Fin 3 → Fin 10 → Fin 10)
    (hDistinct : ∀ {k l : Fin 3}, k ≠ l → ∀ v, f k v ≠ f l v)
    (hTriangle : ∀ {u v w : Fin 10}, u ≠ v → v ≠ w → w ≠ u →
      ∀ i j k : Fin 3, f i u = v → f j v = w → f k w = u → False)
    (hSquare : ∀ {u v w x : Fin 10}, u ≠ w → v ≠ x →
      ∀ i j k l : Fin 3, f i u = v → f j v = w → f k w = x → f l x = u → False)
    (hm0 : f 0 = candidate0 1) (hm1 : f 1 = candidate1 0) (hm2 : f 2 = candidate2 2) :
    False := by
  exact hSquare (u := 1) (v := 4) (w := 9) (x := 5)
      (by decide) (by decide) 1 2 0 2
      (congrFun hm1 _ |>.trans rfl) (congrFun hm2 _ |>.trans rfl) (congrFun hm0 _ |>.trans rfl) (congrFun hm2 _ |>.trans rfl)

set_option linter.unusedVariables false in
private theorem conflict_110 (f : Fin 3 → Fin 10 → Fin 10)
    (hDistinct : ∀ {k l : Fin 3}, k ≠ l → ∀ v, f k v ≠ f l v)
    (hTriangle : ∀ {u v w : Fin 10}, u ≠ v → v ≠ w → w ≠ u →
      ∀ i j k : Fin 3, f i u = v → f j v = w → f k w = u → False)
    (hSquare : ∀ {u v w x : Fin 10}, u ≠ w → v ≠ x →
      ∀ i j k l : Fin 3, f i u = v → f j v = w → f k w = x → f l x = u → False)
    (hm0 : f 0 = candidate0 1) (hm1 : f 1 = candidate1 1) (hm2 : f 2 = candidate2 0) :
    False := by
  exact hTriangle (u := 3) (v := 8) (w := 9)
      (by decide) (by decide) (by decide) 0 2 1
      (congrFun hm0 _ |>.trans rfl) (congrFun hm2 _ |>.trans rfl) (congrFun hm1 _ |>.trans rfl)

set_option linter.unusedVariables false in
private theorem conflict_111 (f : Fin 3 → Fin 10 → Fin 10)
    (hDistinct : ∀ {k l : Fin 3}, k ≠ l → ∀ v, f k v ≠ f l v)
    (hTriangle : ∀ {u v w : Fin 10}, u ≠ v → v ≠ w → w ≠ u →
      ∀ i j k : Fin 3, f i u = v → f j v = w → f k w = u → False)
    (hSquare : ∀ {u v w x : Fin 10}, u ≠ w → v ≠ x →
      ∀ i j k l : Fin 3, f i u = v → f j v = w → f k w = x → f l x = u → False)
    (hm0 : f 0 = candidate0 1) (hm1 : f 1 = candidate1 1) (hm2 : f 2 = candidate2 1) :
    False := by
  exact hSquare (u := 1) (v := 4) (w := 7) (x := 5)
      (by decide) (by decide) 1 0 1 2
      (congrFun hm1 _ |>.trans rfl) (congrFun hm0 _ |>.trans rfl) (congrFun hm1 _ |>.trans rfl) (congrFun hm2 _ |>.trans rfl)

set_option linter.unusedVariables false in
private theorem conflict_112 (f : Fin 3 → Fin 10 → Fin 10)
    (hDistinct : ∀ {k l : Fin 3}, k ≠ l → ∀ v, f k v ≠ f l v)
    (hTriangle : ∀ {u v w : Fin 10}, u ≠ v → v ≠ w → w ≠ u →
      ∀ i j k : Fin 3, f i u = v → f j v = w → f k w = u → False)
    (hSquare : ∀ {u v w x : Fin 10}, u ≠ w → v ≠ x →
      ∀ i j k l : Fin 3, f i u = v → f j v = w → f k w = x → f l x = u → False)
    (hm0 : f 0 = candidate0 1) (hm1 : f 1 = candidate1 1) (hm2 : f 2 = candidate2 2) :
    False := by
  exact hDistinct (by decide : (1:Fin 3) ≠ 2) 6
      (by rw [hm1,hm2]; rfl)

set_option linter.unusedVariables false in
private theorem conflict_120 (f : Fin 3 → Fin 10 → Fin 10)
    (hDistinct : ∀ {k l : Fin 3}, k ≠ l → ∀ v, f k v ≠ f l v)
    (hTriangle : ∀ {u v w : Fin 10}, u ≠ v → v ≠ w → w ≠ u →
      ∀ i j k : Fin 3, f i u = v → f j v = w → f k w = u → False)
    (hSquare : ∀ {u v w x : Fin 10}, u ≠ w → v ≠ x →
      ∀ i j k l : Fin 3, f i u = v → f j v = w → f k w = x → f l x = u → False)
    (hm0 : f 0 = candidate0 1) (hm1 : f 1 = candidate1 2) (hm2 : f 2 = candidate2 0) :
    False := by
  exact hTriangle (u := 2) (v := 6) (w := 7)
      (by decide) (by decide) (by decide) 0 1 2
      (congrFun hm0 _ |>.trans rfl) (congrFun hm1 _ |>.trans rfl) (congrFun hm2 _ |>.trans rfl)

set_option linter.unusedVariables false in
private theorem conflict_121 (f : Fin 3 → Fin 10 → Fin 10)
    (hDistinct : ∀ {k l : Fin 3}, k ≠ l → ∀ v, f k v ≠ f l v)
    (hTriangle : ∀ {u v w : Fin 10}, u ≠ v → v ≠ w → w ≠ u →
      ∀ i j k : Fin 3, f i u = v → f j v = w → f k w = u → False)
    (hSquare : ∀ {u v w x : Fin 10}, u ≠ w → v ≠ x →
      ∀ i j k l : Fin 3, f i u = v → f j v = w → f k w = x → f l x = u → False)
    (hm0 : f 0 = candidate0 1) (hm1 : f 1 = candidate1 2) (hm2 : f 2 = candidate2 1) :
    False := by
  exact hTriangle (u := 2) (v := 6) (w := 7)
      (by decide) (by decide) (by decide) 0 1 2
      (congrFun hm0 _ |>.trans rfl) (congrFun hm1 _ |>.trans rfl) (congrFun hm2 _ |>.trans rfl)

set_option linter.unusedVariables false in
private theorem conflict_122 (f : Fin 3 → Fin 10 → Fin 10)
    (hDistinct : ∀ {k l : Fin 3}, k ≠ l → ∀ v, f k v ≠ f l v)
    (hTriangle : ∀ {u v w : Fin 10}, u ≠ v → v ≠ w → w ≠ u →
      ∀ i j k : Fin 3, f i u = v → f j v = w → f k w = u → False)
    (hSquare : ∀ {u v w x : Fin 10}, u ≠ w → v ≠ x →
      ∀ i j k l : Fin 3, f i u = v → f j v = w → f k w = x → f l x = u → False)
    (hm0 : f 0 = candidate0 1) (hm1 : f 1 = candidate1 2) (hm2 : f 2 = candidate2 2) :
    False := by
  exact hTriangle (u := 2) (v := 6) (w := 7)
      (by decide) (by decide) (by decide) 0 1 2
      (congrFun hm0 _ |>.trans rfl) (congrFun hm1 _ |>.trans rfl) (congrFun hm2 _ |>.trans rfl)

set_option linter.unusedVariables false in
private theorem conflict_200 (f : Fin 3 → Fin 10 → Fin 10)
    (hDistinct : ∀ {k l : Fin 3}, k ≠ l → ∀ v, f k v ≠ f l v)
    (hTriangle : ∀ {u v w : Fin 10}, u ≠ v → v ≠ w → w ≠ u →
      ∀ i j k : Fin 3, f i u = v → f j v = w → f k w = u → False)
    (hSquare : ∀ {u v w x : Fin 10}, u ≠ w → v ≠ x →
      ∀ i j k l : Fin 3, f i u = v → f j v = w → f k w = x → f l x = u → False)
    (hm0 : f 0 = candidate0 2) (hm1 : f 1 = candidate1 0) (hm2 : f 2 = candidate2 0) :
    False := by
  exact hTriangle (u := 3) (v := 8) (w := 9)
      (by decide) (by decide) (by decide) 0 2 1
      (congrFun hm0 _ |>.trans rfl) (congrFun hm2 _ |>.trans rfl) (congrFun hm1 _ |>.trans rfl)

set_option linter.unusedVariables false in
private theorem conflict_201 (f : Fin 3 → Fin 10 → Fin 10)
    (hDistinct : ∀ {k l : Fin 3}, k ≠ l → ∀ v, f k v ≠ f l v)
    (hTriangle : ∀ {u v w : Fin 10}, u ≠ v → v ≠ w → w ≠ u →
      ∀ i j k : Fin 3, f i u = v → f j v = w → f k w = u → False)
    (hSquare : ∀ {u v w x : Fin 10}, u ≠ w → v ≠ x →
      ∀ i j k l : Fin 3, f i u = v → f j v = w → f k w = x → f l x = u → False)
    (hm0 : f 0 = candidate0 2) (hm1 : f 1 = candidate1 0) (hm2 : f 2 = candidate2 1) :
    False := by
  exact hSquare (u := 2) (v := 6) (w := 5) (x := 7)
      (by decide) (by decide) 0 1 0 2
      (congrFun hm0 _ |>.trans rfl) (congrFun hm1 _ |>.trans rfl) (congrFun hm0 _ |>.trans rfl) (congrFun hm2 _ |>.trans rfl)

set_option linter.unusedVariables false in
private theorem conflict_202 (f : Fin 3 → Fin 10 → Fin 10)
    (hDistinct : ∀ {k l : Fin 3}, k ≠ l → ∀ v, f k v ≠ f l v)
    (hTriangle : ∀ {u v w : Fin 10}, u ≠ v → v ≠ w → w ≠ u →
      ∀ i j k : Fin 3, f i u = v → f j v = w → f k w = u → False)
    (hSquare : ∀ {u v w x : Fin 10}, u ≠ w → v ≠ x →
      ∀ i j k l : Fin 3, f i u = v → f j v = w → f k w = x → f l x = u → False)
    (hm0 : f 0 = candidate0 2) (hm1 : f 1 = candidate1 0) (hm2 : f 2 = candidate2 2) :
    False := by
  exact hDistinct (by decide : (0:Fin 3) ≠ 2) 4
      (by rw [hm0,hm2]; rfl)

set_option linter.unusedVariables false in
private theorem conflict_210 (f : Fin 3 → Fin 10 → Fin 10)
    (hDistinct : ∀ {k l : Fin 3}, k ≠ l → ∀ v, f k v ≠ f l v)
    (hTriangle : ∀ {u v w : Fin 10}, u ≠ v → v ≠ w → w ≠ u →
      ∀ i j k : Fin 3, f i u = v → f j v = w → f k w = u → False)
    (hSquare : ∀ {u v w x : Fin 10}, u ≠ w → v ≠ x →
      ∀ i j k l : Fin 3, f i u = v → f j v = w → f k w = x → f l x = u → False)
    (hm0 : f 0 = candidate0 2) (hm1 : f 1 = candidate1 1) (hm2 : f 2 = candidate2 0) :
    False := by
  exact hDistinct (by decide : (0:Fin 3) ≠ 1) 5
      (by rw [hm0,hm1]; rfl)

set_option linter.unusedVariables false in
private theorem conflict_211 (f : Fin 3 → Fin 10 → Fin 10)
    (hDistinct : ∀ {k l : Fin 3}, k ≠ l → ∀ v, f k v ≠ f l v)
    (hTriangle : ∀ {u v w : Fin 10}, u ≠ v → v ≠ w → w ≠ u →
      ∀ i j k : Fin 3, f i u = v → f j v = w → f k w = u → False)
    (hSquare : ∀ {u v w x : Fin 10}, u ≠ w → v ≠ x →
      ∀ i j k l : Fin 3, f i u = v → f j v = w → f k w = x → f l x = u → False)
    (hm0 : f 0 = candidate0 2) (hm1 : f 1 = candidate1 1) (hm2 : f 2 = candidate2 1) :
    False := by
  exact hDistinct (by decide : (0:Fin 3) ≠ 1) 5
      (by rw [hm0,hm1]; rfl)

set_option linter.unusedVariables false in
private theorem conflict_212 (f : Fin 3 → Fin 10 → Fin 10)
    (hDistinct : ∀ {k l : Fin 3}, k ≠ l → ∀ v, f k v ≠ f l v)
    (hTriangle : ∀ {u v w : Fin 10}, u ≠ v → v ≠ w → w ≠ u →
      ∀ i j k : Fin 3, f i u = v → f j v = w → f k w = u → False)
    (hSquare : ∀ {u v w x : Fin 10}, u ≠ w → v ≠ x →
      ∀ i j k l : Fin 3, f i u = v → f j v = w → f k w = x → f l x = u → False)
    (hm0 : f 0 = candidate0 2) (hm1 : f 1 = candidate1 1) (hm2 : f 2 = candidate2 2) :
    False := by
  exact hDistinct (by decide : (0:Fin 3) ≠ 2) 4
      (by rw [hm0,hm2]; rfl)

set_option linter.unusedVariables false in
private theorem conflict_220 (f : Fin 3 → Fin 10 → Fin 10)
    (hDistinct : ∀ {k l : Fin 3}, k ≠ l → ∀ v, f k v ≠ f l v)
    (hTriangle : ∀ {u v w : Fin 10}, u ≠ v → v ≠ w → w ≠ u →
      ∀ i j k : Fin 3, f i u = v → f j v = w → f k w = u → False)
    (hSquare : ∀ {u v w x : Fin 10}, u ≠ w → v ≠ x →
      ∀ i j k l : Fin 3, f i u = v → f j v = w → f k w = x → f l x = u → False)
    (hm0 : f 0 = candidate0 2) (hm1 : f 1 = candidate1 2) (hm2 : f 2 = candidate2 0) :
    False := by
  exact hTriangle (u := 2) (v := 6) (w := 7)
      (by decide) (by decide) (by decide) 0 1 2
      (congrFun hm0 _ |>.trans rfl) (congrFun hm1 _ |>.trans rfl) (congrFun hm2 _ |>.trans rfl)

set_option linter.unusedVariables false in
private theorem conflict_221 (f : Fin 3 → Fin 10 → Fin 10)
    (hDistinct : ∀ {k l : Fin 3}, k ≠ l → ∀ v, f k v ≠ f l v)
    (hTriangle : ∀ {u v w : Fin 10}, u ≠ v → v ≠ w → w ≠ u →
      ∀ i j k : Fin 3, f i u = v → f j v = w → f k w = u → False)
    (hSquare : ∀ {u v w x : Fin 10}, u ≠ w → v ≠ x →
      ∀ i j k l : Fin 3, f i u = v → f j v = w → f k w = x → f l x = u → False)
    (hm0 : f 0 = candidate0 2) (hm1 : f 1 = candidate1 2) (hm2 : f 2 = candidate2 1) :
    False := by
  exact hTriangle (u := 2) (v := 6) (w := 7)
      (by decide) (by decide) (by decide) 0 1 2
      (congrFun hm0 _ |>.trans rfl) (congrFun hm1 _ |>.trans rfl) (congrFun hm2 _ |>.trans rfl)

set_option linter.unusedVariables false in
private theorem conflict_222 (f : Fin 3 → Fin 10 → Fin 10)
    (hDistinct : ∀ {k l : Fin 3}, k ≠ l → ∀ v, f k v ≠ f l v)
    (hTriangle : ∀ {u v w : Fin 10}, u ≠ v → v ≠ w → w ≠ u →
      ∀ i j k : Fin 3, f i u = v → f j v = w → f k w = u → False)
    (hSquare : ∀ {u v w x : Fin 10}, u ≠ w → v ≠ x →
      ∀ i j k l : Fin 3, f i u = v → f j v = w → f k w = x → f l x = u → False)
    (hm0 : f 0 = candidate0 2) (hm1 : f 1 = candidate1 2) (hm2 : f 2 = candidate2 2) :
    False := by
  exact hDistinct (by decide : (0:Fin 3) ≠ 2) 4
      (by rw [hm0,hm2]; rfl)
theorem noNormalizedColoring (f : Fin 3 → Fin 10 → Fin 10)
    (hInv : ∀ k, Function.Involutive (f k))
    (hLoop : ∀ k v, f k v ≠ v)
    (hDistinct : ∀ {k l : Fin 3}, k ≠ l → ∀ v, f k v ≠ f l v)
    (hTriangle : ∀ {u v w : Fin 10}, u ≠ v → v ≠ w → w ≠ u →
      ∀ i j k : Fin 3, f i u = v → f j v = w → f k w = u → False)
    (hSquare : ∀ {u v w x : Fin 10}, u ≠ w → v ≠ x →
      ∀ i j k l : Fin 3, f i u = v → f j v = w → f k w = x → f l x = u → False)
    (h0_0 : f 0 0 = 1)
    (h0_2 : f 0 2 = 6)
    (h0_3 : f 0 3 = 8)
    (h1_0 : f 1 0 = 2)
    (h1_1 : f 1 1 = 4)
    (h1_3 : f 1 3 = 9)
    (h2_0 : f 2 0 = 3)
    (h2_1 : f 2 1 = 5)
    (h2_2 : f 2 2 = 7) :
    False := by
  obtain ⟨m0, hm0⟩ := classify0 (f 0) (hInv 0) (hLoop 0) h0_0 h0_2 h0_3
  obtain ⟨m1, hm1⟩ := classify1 (f 1) (hInv 1) (hLoop 1) h1_0 h1_1 h1_3
  obtain ⟨m2, hm2⟩ := classify2 (f 2) (hInv 2) (hLoop 2) h2_0 h2_1 h2_2
  fin_cases m0 <;> fin_cases m1 <;> fin_cases m2
  · exact conflict_000 f hDistinct hTriangle hSquare hm0 hm1 hm2
  · exact conflict_001 f hDistinct hTriangle hSquare hm0 hm1 hm2
  · exact conflict_002 f hDistinct hTriangle hSquare hm0 hm1 hm2
  · exact conflict_010 f hDistinct hTriangle hSquare hm0 hm1 hm2
  · exact conflict_011 f hDistinct hTriangle hSquare hm0 hm1 hm2
  · exact conflict_012 f hDistinct hTriangle hSquare hm0 hm1 hm2
  · exact conflict_020 f hDistinct hTriangle hSquare hm0 hm1 hm2
  · exact conflict_021 f hDistinct hTriangle hSquare hm0 hm1 hm2
  · exact conflict_022 f hDistinct hTriangle hSquare hm0 hm1 hm2
  · exact conflict_100 f hDistinct hTriangle hSquare hm0 hm1 hm2
  · exact conflict_101 f hDistinct hTriangle hSquare hm0 hm1 hm2
  · exact conflict_102 f hDistinct hTriangle hSquare hm0 hm1 hm2
  · exact conflict_110 f hDistinct hTriangle hSquare hm0 hm1 hm2
  · exact conflict_111 f hDistinct hTriangle hSquare hm0 hm1 hm2
  · exact conflict_112 f hDistinct hTriangle hSquare hm0 hm1 hm2
  · exact conflict_120 f hDistinct hTriangle hSquare hm0 hm1 hm2
  · exact conflict_121 f hDistinct hTriangle hSquare hm0 hm1 hm2
  · exact conflict_122 f hDistinct hTriangle hSquare hm0 hm1 hm2
  · exact conflict_200 f hDistinct hTriangle hSquare hm0 hm1 hm2
  · exact conflict_201 f hDistinct hTriangle hSquare hm0 hm1 hm2
  · exact conflict_202 f hDistinct hTriangle hSquare hm0 hm1 hm2
  · exact conflict_210 f hDistinct hTriangle hSquare hm0 hm1 hm2
  · exact conflict_211 f hDistinct hTriangle hSquare hm0 hm1 hm2
  · exact conflict_212 f hDistinct hTriangle hSquare hm0 hm1 hm2
  · exact conflict_220 f hDistinct hTriangle hSquare hm0 hm1 hm2
  · exact conflict_221 f hDistinct hTriangle hSquare hm0 hm1 hm2
  · exact conflict_222 f hDistinct hTriangle hSquare hm0 hm1 hm2

end CrowdSharpPetersen

private theorem rootedColoringImpossible
    (f : Fin 3 → Fin 10 → Fin 10)
    (hInv : ∀ c, Function.Involutive (f c))
    (hLoop : ∀ c v, f c v ≠ v)
    (hDistinct : ∀ {i j : Fin 3}, i ≠ j → ∀ v, f i v ≠ f j v)
    (hTriangle : ∀ {u v w : Fin 10}, u ≠ v → v ≠ w → w ≠ u →
      ∀ i j k : Fin 3, f i u = v → f j v = w → f k w = u → False)
    (hSquare : ∀ {u v w x : Fin 10}, u ≠ w → v ≠ x →
      ∀ i j k l : Fin 3, f i u = v → f j v = w → f k w = x → f l x = u → False) :
    False := by
  let root : Fin 10 := 0
  let nb (i : Fin 3) := f i root
  let leaf (i j : Fin 3) := f j (nb i)
  have hNb0 (i : Fin 3) : nb i ≠ root := hLoop i root
  have hNb (i j : Fin 3) (hne : i ≠ j) : nb i ≠ nb j := hDistinct hne root
  have hLeaf0 (i j : Fin 3) (hne : i ≠ j) : leaf i j ≠ root := by
    intro he
    have hj := hInv j (nb i)
    change f j (leaf i j) = nb i at hj
    rw [he] at hj
    exact hNb i j hne hj.symm
  have hLeafNb (i j k : Fin 3) (hne : i ≠ j) : leaf i j ≠ nb k := by
    intro he
    by_cases hk : i = k
    · subst k
      exact hLoop j (nb i) he
    exact hTriangle (Ne.symm (hNb0 i)) (hNb i k hk) (hNb0 k)
      i j k rfl he (hInv k root)
  have hLeaf (i j k l : Fin 3) (hij : i ≠ j) (hkl : k ≠ l)
      (hne : i ≠ k ∨ j ≠ l) : leaf i j ≠ leaf k l := by
    intro he
    by_cases hp : i = k
    · subst k
      rcases hne with hn | hn
      · exact hn rfl
      · exact hDistinct hn (nb i) he
    have hh := hInv l (nb k)
    change f l (leaf k l) = nb k at hh
    rw [← he] at hh
    exact hSquare (Ne.symm (hLeaf0 i j hij)) (hNb i k hp)
      i j l k rfl rfl hh (hInv k root)
  let labels : Fin 10 → Fin 10 := ![root, nb 0, nb 1, nb 2, leaf 0 1, leaf 0 2, leaf 1 0, leaf 1 2, leaf 2 0, leaf 2 1]
  have hInj : Function.Injective labels := by
    intro u v huv
    fin_cases u <;> fin_cases v
    · rfl
    · exact False.elim ((hNb0 0) (show nb 0 = root from huv.symm))
    · exact False.elim ((hNb0 1) (show nb 1 = root from huv.symm))
    · exact False.elim ((hNb0 2) (show nb 2 = root from huv.symm))
    · exact False.elim ((hLeaf0 0 1 (by decide)) (show leaf 0 1 = root from huv.symm))
    · exact False.elim ((hLeaf0 0 2 (by decide)) (show leaf 0 2 = root from huv.symm))
    · exact False.elim ((hLeaf0 1 0 (by decide)) (show leaf 1 0 = root from huv.symm))
    · exact False.elim ((hLeaf0 1 2 (by decide)) (show leaf 1 2 = root from huv.symm))
    · exact False.elim ((hLeaf0 2 0 (by decide)) (show leaf 2 0 = root from huv.symm))
    · exact False.elim ((hLeaf0 2 1 (by decide)) (show leaf 2 1 = root from huv.symm))
    · exact False.elim ((hNb0 0) (show nb 0 = root from huv))
    · rfl
    · exact False.elim ((hNb 0 1 (by decide)) (show nb 0 = nb 1 from huv))
    · exact False.elim ((hNb 0 2 (by decide)) (show nb 0 = nb 2 from huv))
    · exact False.elim ((hLeafNb 0 1 0 (by decide)) (show leaf 0 1 = nb 0 from huv.symm))
    · exact False.elim ((hLeafNb 0 2 0 (by decide)) (show leaf 0 2 = nb 0 from huv.symm))
    · exact False.elim ((hLeafNb 1 0 0 (by decide)) (show leaf 1 0 = nb 0 from huv.symm))
    · exact False.elim ((hLeafNb 1 2 0 (by decide)) (show leaf 1 2 = nb 0 from huv.symm))
    · exact False.elim ((hLeafNb 2 0 0 (by decide)) (show leaf 2 0 = nb 0 from huv.symm))
    · exact False.elim ((hLeafNb 2 1 0 (by decide)) (show leaf 2 1 = nb 0 from huv.symm))
    · exact False.elim ((hNb0 1) (show nb 1 = root from huv))
    · exact False.elim ((hNb 1 0 (by decide)) (show nb 1 = nb 0 from huv))
    · rfl
    · exact False.elim ((hNb 1 2 (by decide)) (show nb 1 = nb 2 from huv))
    · exact False.elim ((hLeafNb 0 1 1 (by decide)) (show leaf 0 1 = nb 1 from huv.symm))
    · exact False.elim ((hLeafNb 0 2 1 (by decide)) (show leaf 0 2 = nb 1 from huv.symm))
    · exact False.elim ((hLeafNb 1 0 1 (by decide)) (show leaf 1 0 = nb 1 from huv.symm))
    · exact False.elim ((hLeafNb 1 2 1 (by decide)) (show leaf 1 2 = nb 1 from huv.symm))
    · exact False.elim ((hLeafNb 2 0 1 (by decide)) (show leaf 2 0 = nb 1 from huv.symm))
    · exact False.elim ((hLeafNb 2 1 1 (by decide)) (show leaf 2 1 = nb 1 from huv.symm))
    · exact False.elim ((hNb0 2) (show nb 2 = root from huv))
    · exact False.elim ((hNb 2 0 (by decide)) (show nb 2 = nb 0 from huv))
    · exact False.elim ((hNb 2 1 (by decide)) (show nb 2 = nb 1 from huv))
    · rfl
    · exact False.elim ((hLeafNb 0 1 2 (by decide)) (show leaf 0 1 = nb 2 from huv.symm))
    · exact False.elim ((hLeafNb 0 2 2 (by decide)) (show leaf 0 2 = nb 2 from huv.symm))
    · exact False.elim ((hLeafNb 1 0 2 (by decide)) (show leaf 1 0 = nb 2 from huv.symm))
    · exact False.elim ((hLeafNb 1 2 2 (by decide)) (show leaf 1 2 = nb 2 from huv.symm))
    · exact False.elim ((hLeafNb 2 0 2 (by decide)) (show leaf 2 0 = nb 2 from huv.symm))
    · exact False.elim ((hLeafNb 2 1 2 (by decide)) (show leaf 2 1 = nb 2 from huv.symm))
    · exact False.elim ((hLeaf0 0 1 (by decide)) (show leaf 0 1 = root from huv))
    · exact False.elim ((hLeafNb 0 1 0 (by decide)) (show leaf 0 1 = nb 0 from huv))
    · exact False.elim ((hLeafNb 0 1 1 (by decide)) (show leaf 0 1 = nb 1 from huv))
    · exact False.elim ((hLeafNb 0 1 2 (by decide)) (show leaf 0 1 = nb 2 from huv))
    · rfl
    · exact False.elim ((hLeaf 0 1 0 2 (by decide) (by decide) (by decide)) (show leaf 0 1 = leaf 0 2 from huv))
    · exact False.elim ((hLeaf 0 1 1 0 (by decide) (by decide) (by decide)) (show leaf 0 1 = leaf 1 0 from huv))
    · exact False.elim ((hLeaf 0 1 1 2 (by decide) (by decide) (by decide)) (show leaf 0 1 = leaf 1 2 from huv))
    · exact False.elim ((hLeaf 0 1 2 0 (by decide) (by decide) (by decide)) (show leaf 0 1 = leaf 2 0 from huv))
    · exact False.elim ((hLeaf 0 1 2 1 (by decide) (by decide) (by decide)) (show leaf 0 1 = leaf 2 1 from huv))
    · exact False.elim ((hLeaf0 0 2 (by decide)) (show leaf 0 2 = root from huv))
    · exact False.elim ((hLeafNb 0 2 0 (by decide)) (show leaf 0 2 = nb 0 from huv))
    · exact False.elim ((hLeafNb 0 2 1 (by decide)) (show leaf 0 2 = nb 1 from huv))
    · exact False.elim ((hLeafNb 0 2 2 (by decide)) (show leaf 0 2 = nb 2 from huv))
    · exact False.elim ((hLeaf 0 2 0 1 (by decide) (by decide) (by decide)) (show leaf 0 2 = leaf 0 1 from huv))
    · rfl
    · exact False.elim ((hLeaf 0 2 1 0 (by decide) (by decide) (by decide)) (show leaf 0 2 = leaf 1 0 from huv))
    · exact False.elim ((hLeaf 0 2 1 2 (by decide) (by decide) (by decide)) (show leaf 0 2 = leaf 1 2 from huv))
    · exact False.elim ((hLeaf 0 2 2 0 (by decide) (by decide) (by decide)) (show leaf 0 2 = leaf 2 0 from huv))
    · exact False.elim ((hLeaf 0 2 2 1 (by decide) (by decide) (by decide)) (show leaf 0 2 = leaf 2 1 from huv))
    · exact False.elim ((hLeaf0 1 0 (by decide)) (show leaf 1 0 = root from huv))
    · exact False.elim ((hLeafNb 1 0 0 (by decide)) (show leaf 1 0 = nb 0 from huv))
    · exact False.elim ((hLeafNb 1 0 1 (by decide)) (show leaf 1 0 = nb 1 from huv))
    · exact False.elim ((hLeafNb 1 0 2 (by decide)) (show leaf 1 0 = nb 2 from huv))
    · exact False.elim ((hLeaf 1 0 0 1 (by decide) (by decide) (by decide)) (show leaf 1 0 = leaf 0 1 from huv))
    · exact False.elim ((hLeaf 1 0 0 2 (by decide) (by decide) (by decide)) (show leaf 1 0 = leaf 0 2 from huv))
    · rfl
    · exact False.elim ((hLeaf 1 0 1 2 (by decide) (by decide) (by decide)) (show leaf 1 0 = leaf 1 2 from huv))
    · exact False.elim ((hLeaf 1 0 2 0 (by decide) (by decide) (by decide)) (show leaf 1 0 = leaf 2 0 from huv))
    · exact False.elim ((hLeaf 1 0 2 1 (by decide) (by decide) (by decide)) (show leaf 1 0 = leaf 2 1 from huv))
    · exact False.elim ((hLeaf0 1 2 (by decide)) (show leaf 1 2 = root from huv))
    · exact False.elim ((hLeafNb 1 2 0 (by decide)) (show leaf 1 2 = nb 0 from huv))
    · exact False.elim ((hLeafNb 1 2 1 (by decide)) (show leaf 1 2 = nb 1 from huv))
    · exact False.elim ((hLeafNb 1 2 2 (by decide)) (show leaf 1 2 = nb 2 from huv))
    · exact False.elim ((hLeaf 1 2 0 1 (by decide) (by decide) (by decide)) (show leaf 1 2 = leaf 0 1 from huv))
    · exact False.elim ((hLeaf 1 2 0 2 (by decide) (by decide) (by decide)) (show leaf 1 2 = leaf 0 2 from huv))
    · exact False.elim ((hLeaf 1 2 1 0 (by decide) (by decide) (by decide)) (show leaf 1 2 = leaf 1 0 from huv))
    · rfl
    · exact False.elim ((hLeaf 1 2 2 0 (by decide) (by decide) (by decide)) (show leaf 1 2 = leaf 2 0 from huv))
    · exact False.elim ((hLeaf 1 2 2 1 (by decide) (by decide) (by decide)) (show leaf 1 2 = leaf 2 1 from huv))
    · exact False.elim ((hLeaf0 2 0 (by decide)) (show leaf 2 0 = root from huv))
    · exact False.elim ((hLeafNb 2 0 0 (by decide)) (show leaf 2 0 = nb 0 from huv))
    · exact False.elim ((hLeafNb 2 0 1 (by decide)) (show leaf 2 0 = nb 1 from huv))
    · exact False.elim ((hLeafNb 2 0 2 (by decide)) (show leaf 2 0 = nb 2 from huv))
    · exact False.elim ((hLeaf 2 0 0 1 (by decide) (by decide) (by decide)) (show leaf 2 0 = leaf 0 1 from huv))
    · exact False.elim ((hLeaf 2 0 0 2 (by decide) (by decide) (by decide)) (show leaf 2 0 = leaf 0 2 from huv))
    · exact False.elim ((hLeaf 2 0 1 0 (by decide) (by decide) (by decide)) (show leaf 2 0 = leaf 1 0 from huv))
    · exact False.elim ((hLeaf 2 0 1 2 (by decide) (by decide) (by decide)) (show leaf 2 0 = leaf 1 2 from huv))
    · rfl
    · exact False.elim ((hLeaf 2 0 2 1 (by decide) (by decide) (by decide)) (show leaf 2 0 = leaf 2 1 from huv))
    · exact False.elim ((hLeaf0 2 1 (by decide)) (show leaf 2 1 = root from huv))
    · exact False.elim ((hLeafNb 2 1 0 (by decide)) (show leaf 2 1 = nb 0 from huv))
    · exact False.elim ((hLeafNb 2 1 1 (by decide)) (show leaf 2 1 = nb 1 from huv))
    · exact False.elim ((hLeafNb 2 1 2 (by decide)) (show leaf 2 1 = nb 2 from huv))
    · exact False.elim ((hLeaf 2 1 0 1 (by decide) (by decide) (by decide)) (show leaf 2 1 = leaf 0 1 from huv))
    · exact False.elim ((hLeaf 2 1 0 2 (by decide) (by decide) (by decide)) (show leaf 2 1 = leaf 0 2 from huv))
    · exact False.elim ((hLeaf 2 1 1 0 (by decide) (by decide) (by decide)) (show leaf 2 1 = leaf 1 0 from huv))
    · exact False.elim ((hLeaf 2 1 1 2 (by decide) (by decide) (by decide)) (show leaf 2 1 = leaf 1 2 from huv))
    · exact False.elim ((hLeaf 2 1 2 0 (by decide) (by decide) (by decide)) (show leaf 2 1 = leaf 2 0 from huv))
    · rfl
  let e : Fin 10 ≃ Fin 10 := Equiv.ofBijective labels ⟨hInj,Finite.surjective_of_injective hInj⟩
  let norm (c : Fin 3) (u : Fin 10) := e.symm (f c (e u))
  have pulls {c : Fin 3} {u v : Fin 10} (h : norm c u = v) :
      f c (e u) = e v := by
    simpa only [norm, Equiv.apply_symm_apply] using congrArg e h
  have hni (c : Fin 3) (v : Fin 10) : norm c (norm c v) = v := by
    simp only [norm, Equiv.apply_symm_apply]
    rw [hInv c (e v), Equiv.symm_apply_apply]
  have hnl (c : Fin 3) (v : Fin 10) : norm c v ≠ v :=
    fun h => hLoop c (e v) (pulls h)
  have hnd {i j : Fin 3} (hne : i ≠ j) (v : Fin 10) : norm i v ≠ norm j v := by
    intro h
    exact hDistinct hne (e v) (by simpa only [norm, Equiv.apply_symm_apply] using congrArg e h)
  have hnt {u v w : Fin 10} (h1 : u ≠ v) (h2 : v ≠ w) (h3 : w ≠ u)
      (i j k : Fin 3) (h4 : norm i u=v) (h5 : norm j v=w) (h6 : norm k w=u) : False :=
    hTriangle (e.injective.ne h1) (e.injective.ne h2) (e.injective.ne h3) i j k
      (pulls h4) (pulls h5) (pulls h6)
  have hns {u v w x : Fin 10} (h1 : u ≠ w) (h2 : v ≠ x)
      (i j k l : Fin 3) (h3 : norm i u=v) (h4 : norm j v=w)
      (h5 : norm k w=x) (h6 : norm l x=u) : False :=
    hSquare (e.injective.ne h1) (e.injective.ne h2) i j k l
      (pulls h3) (pulls h4) (pulls h5) (pulls h6)
  have seed (i : Fin 3) (u v : Fin 10) (he : f i (labels u) = labels v) :
      norm i u = v := by
    apply e.injective
    rw [show e (norm i u) = f i (e u) by simp only [norm, Equiv.apply_symm_apply]]
    exact he
  exact CrowdSharpPetersen.noNormalizedColoring norm hni hnl hnd hnt hns
    (seed 0 0 1 rfl)
    (seed 0 2 6 rfl)
    (seed 0 3 8 rfl)
    (seed 1 0 2 rfl)
    (seed 1 1 4 rfl)
    (seed 1 3 9 rfl)
    (seed 2 0 3 rfl)
    (seed 2 1 5 rfl)
    (seed 2 2 7 rfl)

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under vi/b54-vizing-petersen-class2/ (exclude .lake/) -/


open Classical

namespace SharpBounds

/-- Airtight Mathlib-bound spec for Petersen Graph Class-2 Edge Chromatic Number `χ'(Petersen) ≥ C` (exact `4`):
    for every `srg(10, 3, 0, 1)`, no symmetric `k`-edge-coloring with `k < C` properly colors its edges. -/
def target_pred (C : ℝ) : Prop :=
  ∀ adj : Fin 10 → Fin 10 → Bool,
    (∀ u, adj u u = false) → (∀ u v, adj u v = adj v u) →
    (∀ u, (Finset.univ.filter (fun v : Fin 10 => adj u v = true)).card = 3) →
    (∀ u v, u ≠ v → adj u v = true →
      (Finset.univ.filter (fun w : Fin 10 => adj u w = true ∧ adj v w = true)).card = 0) →
    (∀ u v, u ≠ v → adj u v = false →
      (Finset.univ.filter (fun w : Fin 10 => adj u w = true ∧ adj v w = true)).card = 1) →
    ∀ (k : ℕ), (k : ℝ) < C → ∀ ecol : Fin 10 → Fin 10 → Fin k,
      (∀ u v, ecol u v = ecol v u) →
      ∃ u v w : Fin 10, v ≠ w ∧ adj u v = true ∧ adj u w = true ∧ ecol u v = ecol u w

theorem target_bound : target_pred (4) := by
  intro adj hlo hs hdeg hno hyes k hk ecol hec
  by_contra! hBad
  have hk3 : k ≤ 3 := by
    have hk4 : k < 4 := by exact_mod_cast hk
    omega
  let col (u v : Fin 10) : Fin 3 := Fin.castLE hk3 (ecol u v)
  have hcs (u v : Fin 10) : col u v = col v u := congrArg (Fin.castLE hk3) (hec u v)
  have hproper (u v w : Fin 10) (hv : adj u v = true) (hw : adj u w = true)
      (he : col u v = col u w) : v = w := by
    by_contra hn
    have hvEq := congrArg (fun x : Fin 3 => x.val) he
    exact hBad u v w hn hv hw (Fin.ext hvEq)
  have hsym (u v : Fin 10) (h : adj u v = true) : adj v u = true := by
    rwa [← hs u v]
  have chooseColor (u : Fin 10) (c : Fin 3) :
      ∃ v : Fin 10, adj u v = true ∧ col u v = c := by
    let S := Finset.univ.filter fun v : Fin 10 => adj u v = true
    have hm (v : Fin 10) : v ∈ S ↔ adj u v = true := by
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
    have hCard : (S.image (col u)).card = 3 :=
      (Finset.card_image_of_injOn (fun v hv w hw he => hproper u v w ((hm v).1 hv) ((hm w).1 hw) he)).trans (hdeg u)
    have hEq : S.image (col u) = Finset.univ := Finset.eq_of_subset_of_card_le
      (Finset.subset_univ _) (by rw [Finset.card_univ, Fintype.card_fin, hCard])
    have hmem : c ∈ S.image (col u) := by rw [hEq]; exact Finset.mem_univ c
    obtain ⟨v,hv,hc⟩ := Finset.mem_image.1 hmem
    exact ⟨v,(hm v).1 hv,hc⟩
  choose walk hA hC using chooseColor
  let f (c : Fin 3) (v : Fin 10) := walk v c
  have hfA (u : Fin 10) (c : Fin 3) : adj u (f c u) = true := hA u c
  have hfC (u : Fin 10) (c : Fin 3) : col u (f c u) = c := hC u c
  have hInv (c : Fin 3) (u : Fin 10) : f c (f c u) = u :=
    hproper (f c u) (f c (f c u)) u (hfA _ _) (hsym _ _ (hfA _ _))
      ((hfC _ _).trans (((hcs u (f c u)).symm.trans (hfC u c))).symm)
  have hLoop (c : Fin 3) (u : Fin 10) : f c u ≠ u := by
    intro he
    have ha := hfA u c
    rw [he,hlo] at ha
    contradiction
  have hDistinct {i j : Fin 3} (hn : i ≠ j) (v : Fin 10) : f i v ≠ f j v := by
    intro h
    have hcol := hfC v i
    rw [h] at hcol
    exact hn (hcol.symm.trans (hfC v j))
  have hTriangle {u v w : Fin 10} (huv : u ≠ v) (_ : v ≠ w) (_ : w ≠ u)
      (i j l : Fin 3) (h1 : f i u = v) (h2 : f j v = w) (h3 : f l w = u) : False := by
    have e1 : adj u v = true := h1 ▸ hfA u i
    have e2 : adj v w = true := h2 ▸ hfA v j
    have e3 : adj w u = true := h3 ▸ hfA w l
    have hw : w ∈ Finset.univ.filter (fun t : Fin 10 => adj u t = true ∧ adj v t = true) := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨hsym w u e3,e2⟩
    have hpos := Finset.card_pos.mpr ⟨w,hw⟩
    rw [hno u v huv e1] at hpos
    omega
  have hSquare {u v w x : Fin 10} (huw : u ≠ w) (hvx : v ≠ x)
      (i j l m : Fin 3) (h1 : f i u = v) (h2 : f j v = w)
      (h3 : f l w = x) (h4 : f m x = u) : False := by
    have e1 : adj u v = true := h1 ▸ hfA u i
    have e2 : adj v w = true := h2 ▸ hfA v j
    have e3 : adj w x = true := h3 ▸ hfA w l
    have e4 : adj x u = true := h4 ▸ hfA x m
    let S := Finset.univ.filter fun t : Fin 10 => adj u t = true ∧ adj w t = true
    have hS (t : Fin 10) : t ∈ S ↔ adj u t = true ∧ adj w t = true := by
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
    have hsub : ({v,x} : Finset (Fin 10)) ⊆ S := by
      intro t ht
      simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl
      · exact (hS _).2 ⟨e1,hsym _ _ e2⟩
      · exact (hS _).2 ⟨hsym _ _ e4,e3⟩
    have hc : 2 ≤ S.card := by
      have hPair : ({v,x} : Finset (Fin 10)).card = 2 := by
        rw [Finset.card_insert_of_notMem (by simpa only [Finset.mem_singleton] using hvx)]
        rfl
      exact hPair ▸ Finset.card_le_card hsub
    rcases h : adj u w with _ | _
    · have h0 := hyes u w huw h
      change S.card = 1 at h0
      omega
    · have h0 := hno u w huw h
      change S.card = 0 at h0
      omega
  exact rootedColoringImpossible f hInv hLoop hDistinct hTriangle hSquare

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
