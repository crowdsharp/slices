import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Tauto

open scoped Classical

namespace SharpBounds

/-- Interdisciplinary Open-Problem Frontier Constant — 4-Partite Intersecting Hypergraph Transversal Cap (ν(H) = 1 ⟹ τ(H) ≤ C) (`ryser-r4-intersecting-transversal-cap`):
    Vertex-cover ceiling C for intersecting 4-partite 4-uniform hypergraphs (baseline 4, Gyarfas sharp 3). -/
def RyserR4IntersectingTransversalCapBound (C : ℝ) : Prop :=
  ∀ (m E : ℕ) (edge : Fin E → Fin 4 → Fin m),
    1 ≤ E →
    (∀ e₁ e₂ : Fin E, ∃ p : Fin 4, edge e₁ p = edge e₂ p) →
    ∃ T : Fin 4 → Finset (Fin m),
      ((∑ p : Fin 4, (T p).card : ℕ) : ℝ) ≤ C ∧
      ∀ e : Fin E, ∃ p : Fin 4, edge e p ∈ T p

end SharpBounds

namespace SharpBounds

private def Meets {m E : ℕ} (edge : Fin E → Fin 4 → Fin m) :=
  ∀ e f, edge e 0=edge f 0 ∨ edge e 1=edge f 1 ∨ edge e 2=edge f 2 ∨ edge e 3=edge f 3
private def Avoids {m E : ℕ} (edge : Fin E → Fin 4 → Fin m) :=
  ∀ (i j l : Fin 4) (x y z : Fin m),∃ e,edge e i≠x ∧ edge e j≠y ∧ edge e l≠z

private theorem coverOfThree {m E : ℕ} (edge : Fin E → Fin 4 → Fin m) (i j l : Fin 4) (x y z : Fin m)
    (h : ∀ e,edge e i=x ∨ edge e j=y ∨ edge e l=z) :
    ∃ T : Fin 4 → Finset (Fin m),((∑ p,(T p).card : ℕ):ℝ)≤3 ∧ ∀ e,∃ p,edge e p∈T p := by
  classical
  let one (a : Fin 4) (v : Fin m) (p : Fin 4) : Finset (Fin m) := if p=a then {v} else ∅
  let T (p : Fin 4) := (one i x p ∪ one j y p) ∪ one l z p
  have hone (a : Fin 4) (v : Fin m) : (∑ p,(one a v p).card)=1 := by
    simp [one,apply_ite Finset.card]
  have hT (p : Fin 4) : (T p).card ≤ (one i x p).card+(one j y p).card+(one l z p).card :=
    (Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _)
  have hc := Finset.sum_le_sum (s:=Finset.univ) (fun p _ => hT p)
  simp only [Finset.sum_add_distrib,hone] at hc
  refine ⟨T,by exact_mod_cast hc,?_⟩
  intro e
  rcases h e with he|he|he
  · exact ⟨i,by simp [T,one,he]⟩
  · exact ⟨j,by simp [T,one,he]⟩
  · exact ⟨l,by simp [T,one,he]⟩
private theorem ryserCase33 {m E : ℕ} (edge : Fin E → Fin 4 → Fin m) (meet : Meets edge) (avoid : Avoids edge) (e0 e1 e2 e3 e4 e5 : Fin E)
    (h1_0_0 : edge e1 0 ≠ edge e0 0)
    (h1_1_0 : edge e1 1 ≠ edge e0 1)
    (h1_2_0 : edge e1 2 ≠ edge e0 2)
    (h1_3 : edge e1 3 = edge e0 3)
    (h2_0_0 : edge e2 0 ≠ edge e0 0)
    (h2_0_1 : edge e2 0 ≠ edge e1 0)
    (h2_1 : edge e2 1 = edge e1 1)
    (h2_2 : edge e2 2 = edge e0 2)
    (h2_3_0 : edge e2 3 ≠ edge e0 3)
    (h3_0 : edge e3 0 = edge e2 0)
    (h3_1_0 : edge e3 1 ≠ edge e0 1)
    (h3_1_1 : edge e3 1 ≠ edge e1 1)
    (h3_2_0 : edge e3 2 ≠ edge e0 2)
    (h3_2_1 : edge e3 2 ≠ edge e1 2)
    (h3_3 : edge e3 3 = edge e0 3)
    (h4_0 : edge e4 0 = edge e1 0)
    (h4_1 : edge e4 1 = edge e0 1)
    (h4_2 : edge e4 2 = edge e3 2)
    (h4_3 : edge e4 3 = edge e2 3)
    (h5_0_0 : edge e5 0 ≠ edge e0 0)
    (h5_0_1 : edge e5 0 ≠ edge e1 0)
    (h5_0_2 : edge e5 0 ≠ edge e2 0)
    (h5_1 : edge e5 1 = edge e1 1)
    (h5_2 : edge e5 2 = edge e3 2)
    (h5_3 : edge e5 3 = edge e0 3)
    : False := by
  obtain ⟨e6,a₀,a₁,a₂⟩ := avoid 0 3 3 (edge e0 0) (edge e0 3) (edge e2 3)
  have m0 := meet e6 e0
  have m1 := meet e6 e1
  have m2 := meet e6 e2
  have m3 := meet e6 e3
  have m4 := meet e6 e4
  have m5 := meet e6 e5
  clear meet avoid
  grind only

private theorem ryserCase32 {m E : ℕ} (edge : Fin E → Fin 4 → Fin m) (meet : Meets edge) (avoid : Avoids edge) (e0 e1 e2 e3 e4 e5 : Fin E)
    (h1_0_0 : edge e1 0 ≠ edge e0 0)
    (h1_1_0 : edge e1 1 ≠ edge e0 1)
    (h1_2_0 : edge e1 2 ≠ edge e0 2)
    (h1_3 : edge e1 3 = edge e0 3)
    (h2_0_0 : edge e2 0 ≠ edge e0 0)
    (h2_0_1 : edge e2 0 ≠ edge e1 0)
    (h2_1 : edge e2 1 = edge e1 1)
    (h2_2 : edge e2 2 = edge e0 2)
    (h2_3_0 : edge e2 3 ≠ edge e0 3)
    (h3_0 : edge e3 0 = edge e2 0)
    (h3_1_0 : edge e3 1 ≠ edge e0 1)
    (h3_1_1 : edge e3 1 ≠ edge e1 1)
    (h3_2_0 : edge e3 2 ≠ edge e0 2)
    (h3_2_1 : edge e3 2 ≠ edge e1 2)
    (h3_3 : edge e3 3 = edge e0 3)
    (h4_0 : edge e4 0 = edge e1 0)
    (h4_1 : edge e4 1 = edge e0 1)
    (h4_2 : edge e4 2 = edge e3 2)
    (h4_3 : edge e4 3 = edge e2 3)
    (h5_0_0 : edge e5 0 ≠ edge e0 0)
    (h5_0_1 : edge e5 0 ≠ edge e1 0)
    (h5_0_2 : edge e5 0 ≠ edge e2 0)
    (h5_1 : edge e5 1 = edge e0 1)
    (h5_2 : edge e5 2 = edge e0 2)
    (h5_3 : edge e5 3 = edge e0 3)
    : False := by
  obtain ⟨e6,a₀,a₁,a₂⟩ := avoid 0 0 3 (edge e1 0) (edge e2 0) (edge e0 3)
  have m0 := meet e6 e0
  have m1 := meet e6 e1
  have m2 := meet e6 e2
  have m3 := meet e6 e3
  have m4 := meet e6 e4
  have m5 := meet e6 e5
  clear meet avoid
  grind only

private theorem ryserCase31 {m E : ℕ} (edge : Fin E → Fin 4 → Fin m) (meet : Meets edge) (avoid : Avoids edge) (e0 e1 e2 e3 e4 : Fin E)
    (h1_0_0 : edge e1 0 ≠ edge e0 0)
    (h1_1_0 : edge e1 1 ≠ edge e0 1)
    (h1_2_0 : edge e1 2 ≠ edge e0 2)
    (h1_3 : edge e1 3 = edge e0 3)
    (h2_0_0 : edge e2 0 ≠ edge e0 0)
    (h2_0_1 : edge e2 0 ≠ edge e1 0)
    (h2_1 : edge e2 1 = edge e1 1)
    (h2_2 : edge e2 2 = edge e0 2)
    (h2_3_0 : edge e2 3 ≠ edge e0 3)
    (h3_0 : edge e3 0 = edge e2 0)
    (h3_1_0 : edge e3 1 ≠ edge e0 1)
    (h3_1_1 : edge e3 1 ≠ edge e1 1)
    (h3_2_0 : edge e3 2 ≠ edge e0 2)
    (h3_2_1 : edge e3 2 ≠ edge e1 2)
    (h3_3 : edge e3 3 = edge e0 3)
    (h4_0 : edge e4 0 = edge e1 0)
    (h4_1 : edge e4 1 = edge e0 1)
    (h4_2 : edge e4 2 = edge e3 2)
    (h4_3 : edge e4 3 = edge e2 3)
    : False := by
  obtain ⟨e5,a₀,a₁,a₂⟩ := avoid 0 0 0 (edge e0 0) (edge e1 0) (edge e2 0)
  have m0 := meet e5 e0
  have m1 := meet e5 e1
  have m2 := meet e5 e2
  have m3 := meet e5 e3
  have m4 := meet e5 e4
  have denied0 : edge e5 0 ≠ edge e0 0 → edge e5 0 ≠ edge e1 0 → edge e5 0 ≠ edge e2 0 → edge e5 1 = edge e0 1 → edge e5 2 = edge e0 2 → edge e5 3 = edge e0 3 → False :=
    fun h5_0_0 h5_0_1 h5_0_2 h5_1 h5_2 h5_3 => ryserCase32 edge meet avoid e0 e1 e2 e3 e4 e5 h1_0_0 h1_1_0 h1_2_0 h1_3 h2_0_0 h2_0_1 h2_1 h2_2 h2_3_0 h3_0 h3_1_0 h3_1_1 h3_2_0 h3_2_1 h3_3 h4_0 h4_1 h4_2 h4_3 h5_0_0 h5_0_1 h5_0_2 h5_1 h5_2 h5_3
  have denied1 : edge e5 0 ≠ edge e0 0 → edge e5 0 ≠ edge e1 0 → edge e5 0 ≠ edge e2 0 → edge e5 1 = edge e1 1 → edge e5 2 = edge e3 2 → edge e5 3 = edge e0 3 → False :=
    fun h5_0_0 h5_0_1 h5_0_2 h5_1 h5_2 h5_3 => ryserCase33 edge meet avoid e0 e1 e2 e3 e4 e5 h1_0_0 h1_1_0 h1_2_0 h1_3 h2_0_0 h2_0_1 h2_1 h2_2 h2_3_0 h3_0 h3_1_0 h3_1_1 h3_2_0 h3_2_1 h3_3 h4_0 h4_1 h4_2 h4_3 h5_0_0 h5_0_1 h5_0_2 h5_1 h5_2 h5_3
  clear meet avoid
  grind only

private theorem ryserCase30 {m E : ℕ} (edge : Fin E → Fin 4 → Fin m) (meet : Meets edge) (avoid : Avoids edge) (e0 e1 e2 e3 e4 e5 : Fin E)
    (h1_0_0 : edge e1 0 ≠ edge e0 0)
    (h1_1_0 : edge e1 1 ≠ edge e0 1)
    (h1_2_0 : edge e1 2 ≠ edge e0 2)
    (h1_3 : edge e1 3 = edge e0 3)
    (h2_0_0 : edge e2 0 ≠ edge e0 0)
    (h2_0_1 : edge e2 0 ≠ edge e1 0)
    (h2_1 : edge e2 1 = edge e1 1)
    (h2_2 : edge e2 2 = edge e0 2)
    (h2_3_0 : edge e2 3 ≠ edge e0 3)
    (h3_0 : edge e3 0 = edge e2 0)
    (h3_1_0 : edge e3 1 ≠ edge e0 1)
    (h3_1_1 : edge e3 1 ≠ edge e1 1)
    (h3_2_0 : edge e3 2 ≠ edge e0 2)
    (h3_2_1 : edge e3 2 ≠ edge e1 2)
    (h3_3 : edge e3 3 = edge e0 3)
    (h4_0 : edge e4 0 = edge e0 0)
    (h4_1 : edge e4 1 = edge e3 1)
    (h4_2 : edge e4 2 = edge e1 2)
    (h4_3 : edge e4 3 = edge e2 3)
    (h5_0_0 : edge e5 0 ≠ edge e0 0)
    (h5_0_1 : edge e5 0 ≠ edge e1 0)
    (h5_0_2 : edge e5 0 ≠ edge e2 0)
    (h5_1 : edge e5 1 = edge e3 1)
    (h5_2 : edge e5 2 = edge e0 2)
    (h5_3 : edge e5 3 = edge e0 3)
    : False := by
  obtain ⟨e6,a₀,a₁,a₂⟩ := avoid 0 2 3 (edge e0 0) (edge e0 2) (edge e0 3)
  have m0 := meet e6 e0
  have m1 := meet e6 e1
  have m2 := meet e6 e2
  have m3 := meet e6 e3
  have m4 := meet e6 e4
  have m5 := meet e6 e5
  clear meet avoid
  grind only

private theorem ryserCase29 {m E : ℕ} (edge : Fin E → Fin 4 → Fin m) (meet : Meets edge) (avoid : Avoids edge) (e0 e1 e2 e3 e4 e5 : Fin E)
    (h1_0_0 : edge e1 0 ≠ edge e0 0)
    (h1_1_0 : edge e1 1 ≠ edge e0 1)
    (h1_2_0 : edge e1 2 ≠ edge e0 2)
    (h1_3 : edge e1 3 = edge e0 3)
    (h2_0_0 : edge e2 0 ≠ edge e0 0)
    (h2_0_1 : edge e2 0 ≠ edge e1 0)
    (h2_1 : edge e2 1 = edge e1 1)
    (h2_2 : edge e2 2 = edge e0 2)
    (h2_3_0 : edge e2 3 ≠ edge e0 3)
    (h3_0 : edge e3 0 = edge e2 0)
    (h3_1_0 : edge e3 1 ≠ edge e0 1)
    (h3_1_1 : edge e3 1 ≠ edge e1 1)
    (h3_2_0 : edge e3 2 ≠ edge e0 2)
    (h3_2_1 : edge e3 2 ≠ edge e1 2)
    (h3_3 : edge e3 3 = edge e0 3)
    (h4_0 : edge e4 0 = edge e0 0)
    (h4_1 : edge e4 1 = edge e3 1)
    (h4_2 : edge e4 2 = edge e1 2)
    (h4_3 : edge e4 3 = edge e2 3)
    (h5_0_0 : edge e5 0 ≠ edge e0 0)
    (h5_0_1 : edge e5 0 ≠ edge e1 0)
    (h5_0_2 : edge e5 0 ≠ edge e2 0)
    (h5_1 : edge e5 1 = edge e1 1)
    (h5_2 : edge e5 2 = edge e1 2)
    (h5_3 : edge e5 3 = edge e0 3)
    : False := by
  obtain ⟨e6,a₀,a₁,a₂⟩ := avoid 0 0 3 (edge e0 0) (edge e2 0) (edge e0 3)
  have m0 := meet e6 e0
  have m1 := meet e6 e1
  have m2 := meet e6 e2
  have m3 := meet e6 e3
  have m4 := meet e6 e4
  have m5 := meet e6 e5
  clear meet avoid
  grind only

private theorem ryserCase28 {m E : ℕ} (edge : Fin E → Fin 4 → Fin m) (meet : Meets edge) (avoid : Avoids edge) (e0 e1 e2 e3 e4 : Fin E)
    (h1_0_0 : edge e1 0 ≠ edge e0 0)
    (h1_1_0 : edge e1 1 ≠ edge e0 1)
    (h1_2_0 : edge e1 2 ≠ edge e0 2)
    (h1_3 : edge e1 3 = edge e0 3)
    (h2_0_0 : edge e2 0 ≠ edge e0 0)
    (h2_0_1 : edge e2 0 ≠ edge e1 0)
    (h2_1 : edge e2 1 = edge e1 1)
    (h2_2 : edge e2 2 = edge e0 2)
    (h2_3_0 : edge e2 3 ≠ edge e0 3)
    (h3_0 : edge e3 0 = edge e2 0)
    (h3_1_0 : edge e3 1 ≠ edge e0 1)
    (h3_1_1 : edge e3 1 ≠ edge e1 1)
    (h3_2_0 : edge e3 2 ≠ edge e0 2)
    (h3_2_1 : edge e3 2 ≠ edge e1 2)
    (h3_3 : edge e3 3 = edge e0 3)
    (h4_0 : edge e4 0 = edge e0 0)
    (h4_1 : edge e4 1 = edge e3 1)
    (h4_2 : edge e4 2 = edge e1 2)
    (h4_3 : edge e4 3 = edge e2 3)
    : False := by
  obtain ⟨e5,a₀,a₁,a₂⟩ := avoid 0 0 0 (edge e0 0) (edge e1 0) (edge e2 0)
  have m0 := meet e5 e0
  have m1 := meet e5 e1
  have m2 := meet e5 e2
  have m3 := meet e5 e3
  have m4 := meet e5 e4
  have denied0 : edge e5 0 ≠ edge e0 0 → edge e5 0 ≠ edge e1 0 → edge e5 0 ≠ edge e2 0 → edge e5 1 = edge e1 1 → edge e5 2 = edge e1 2 → edge e5 3 = edge e0 3 → False :=
    fun h5_0_0 h5_0_1 h5_0_2 h5_1 h5_2 h5_3 => ryserCase29 edge meet avoid e0 e1 e2 e3 e4 e5 h1_0_0 h1_1_0 h1_2_0 h1_3 h2_0_0 h2_0_1 h2_1 h2_2 h2_3_0 h3_0 h3_1_0 h3_1_1 h3_2_0 h3_2_1 h3_3 h4_0 h4_1 h4_2 h4_3 h5_0_0 h5_0_1 h5_0_2 h5_1 h5_2 h5_3
  have denied1 : edge e5 0 ≠ edge e0 0 → edge e5 0 ≠ edge e1 0 → edge e5 0 ≠ edge e2 0 → edge e5 1 = edge e3 1 → edge e5 2 = edge e0 2 → edge e5 3 = edge e0 3 → False :=
    fun h5_0_0 h5_0_1 h5_0_2 h5_1 h5_2 h5_3 => ryserCase30 edge meet avoid e0 e1 e2 e3 e4 e5 h1_0_0 h1_1_0 h1_2_0 h1_3 h2_0_0 h2_0_1 h2_1 h2_2 h2_3_0 h3_0 h3_1_0 h3_1_1 h3_2_0 h3_2_1 h3_3 h4_0 h4_1 h4_2 h4_3 h5_0_0 h5_0_1 h5_0_2 h5_1 h5_2 h5_3
  clear meet avoid
  grind only

private theorem ryserCase27 {m E : ℕ} (edge : Fin E → Fin 4 → Fin m) (meet : Meets edge) (avoid : Avoids edge) (e0 e1 e2 e3 : Fin E)
    (h1_0_0 : edge e1 0 ≠ edge e0 0)
    (h1_1_0 : edge e1 1 ≠ edge e0 1)
    (h1_2_0 : edge e1 2 ≠ edge e0 2)
    (h1_3 : edge e1 3 = edge e0 3)
    (h2_0_0 : edge e2 0 ≠ edge e0 0)
    (h2_0_1 : edge e2 0 ≠ edge e1 0)
    (h2_1 : edge e2 1 = edge e1 1)
    (h2_2 : edge e2 2 = edge e0 2)
    (h2_3_0 : edge e2 3 ≠ edge e0 3)
    (h3_0 : edge e3 0 = edge e2 0)
    (h3_1_0 : edge e3 1 ≠ edge e0 1)
    (h3_1_1 : edge e3 1 ≠ edge e1 1)
    (h3_2_0 : edge e3 2 ≠ edge e0 2)
    (h3_2_1 : edge e3 2 ≠ edge e1 2)
    (h3_3 : edge e3 3 = edge e0 3)
    : False := by
  obtain ⟨e4,a₀,a₁,a₂⟩ := avoid 0 1 2 (edge e2 0) (edge e1 1) (edge e0 2)
  have m0 := meet e4 e0
  have m1 := meet e4 e1
  have m2 := meet e4 e2
  have m3 := meet e4 e3
  have denied0 : edge e4 0 = edge e0 0 → edge e4 1 = edge e3 1 → edge e4 2 = edge e1 2 → edge e4 3 = edge e2 3 → False :=
    fun h4_0 h4_1 h4_2 h4_3 => ryserCase28 edge meet avoid e0 e1 e2 e3 e4 h1_0_0 h1_1_0 h1_2_0 h1_3 h2_0_0 h2_0_1 h2_1 h2_2 h2_3_0 h3_0 h3_1_0 h3_1_1 h3_2_0 h3_2_1 h3_3 h4_0 h4_1 h4_2 h4_3
  have denied1 : edge e4 0 = edge e1 0 → edge e4 1 = edge e0 1 → edge e4 2 = edge e3 2 → edge e4 3 = edge e2 3 → False :=
    fun h4_0 h4_1 h4_2 h4_3 => ryserCase31 edge meet avoid e0 e1 e2 e3 e4 h1_0_0 h1_1_0 h1_2_0 h1_3 h2_0_0 h2_0_1 h2_1 h2_2 h2_3_0 h3_0 h3_1_0 h3_1_1 h3_2_0 h3_2_1 h3_3 h4_0 h4_1 h4_2 h4_3
  clear meet avoid
  grind only

private theorem ryserCase26 {m E : ℕ} (edge : Fin E → Fin 4 → Fin m) (meet : Meets edge) (avoid : Avoids edge) (e0 e1 e2 e3 : Fin E)
    (h1_0_0 : edge e1 0 ≠ edge e0 0)
    (h1_1_0 : edge e1 1 ≠ edge e0 1)
    (h1_2_0 : edge e1 2 ≠ edge e0 2)
    (h1_3 : edge e1 3 = edge e0 3)
    (h2_0_0 : edge e2 0 ≠ edge e0 0)
    (h2_0_1 : edge e2 0 ≠ edge e1 0)
    (h2_1 : edge e2 1 = edge e1 1)
    (h2_2 : edge e2 2 = edge e0 2)
    (h2_3_0 : edge e2 3 ≠ edge e0 3)
    (h3_0 : edge e3 0 = edge e2 0)
    (h3_1_0 : edge e3 1 ≠ edge e0 1)
    (h3_1_1 : edge e3 1 ≠ edge e1 1)
    (h3_2 : edge e3 2 = edge e1 2)
    (h3_3 : edge e3 3 = edge e0 3)
    : False := by
  obtain ⟨e4,a₀,a₁,a₂⟩ := avoid 2 2 3 (edge e0 2) (edge e1 2) (edge e0 3)
  have m0 := meet e4 e0
  have m1 := meet e4 e1
  have m2 := meet e4 e2
  have m3 := meet e4 e3
  clear meet avoid
  grind only

private theorem ryserCase25 {m E : ℕ} (edge : Fin E → Fin 4 → Fin m) (meet : Meets edge) (avoid : Avoids edge) (e0 e1 e2 e3 e4 e5 : Fin E)
    (h1_0_0 : edge e1 0 ≠ edge e0 0)
    (h1_1_0 : edge e1 1 ≠ edge e0 1)
    (h1_2_0 : edge e1 2 ≠ edge e0 2)
    (h1_3 : edge e1 3 = edge e0 3)
    (h2_0_0 : edge e2 0 ≠ edge e0 0)
    (h2_0_1 : edge e2 0 ≠ edge e1 0)
    (h2_1 : edge e2 1 = edge e1 1)
    (h2_2 : edge e2 2 = edge e0 2)
    (h2_3_0 : edge e2 3 ≠ edge e0 3)
    (h3_0 : edge e3 0 = edge e0 0)
    (h3_1_0 : edge e3 1 ≠ edge e0 1)
    (h3_1_1 : edge e3 1 ≠ edge e1 1)
    (h3_2 : edge e3 2 = edge e1 2)
    (h3_3 : edge e3 3 = edge e2 3)
    (h4_0 : edge e4 0 = edge e2 0)
    (h4_1 : edge e4 1 = edge e3 1)
    (h4_2_0 : edge e4 2 ≠ edge e0 2)
    (h4_2_1 : edge e4 2 ≠ edge e1 2)
    (h4_3 : edge e4 3 = edge e0 3)
    (h5_0_0 : edge e5 0 ≠ edge e0 0)
    (h5_0_1 : edge e5 0 ≠ edge e1 0)
    (h5_0_2 : edge e5 0 ≠ edge e2 0)
    (h5_1 : edge e5 1 = edge e3 1)
    (h5_2 : edge e5 2 = edge e0 2)
    (h5_3 : edge e5 3 = edge e0 3)
    : False := by
  obtain ⟨e6,a₀,a₁,a₂⟩ := avoid 0 2 3 (edge e0 0) (edge e0 2) (edge e0 3)
  have m0 := meet e6 e0
  have m1 := meet e6 e1
  have m2 := meet e6 e2
  have m3 := meet e6 e3
  have m4 := meet e6 e4
  have m5 := meet e6 e5
  clear meet avoid
  grind only

private theorem ryserCase24 {m E : ℕ} (edge : Fin E → Fin 4 → Fin m) (meet : Meets edge) (avoid : Avoids edge) (e0 e1 e2 e3 e4 e5 : Fin E)
    (h1_0_0 : edge e1 0 ≠ edge e0 0)
    (h1_1_0 : edge e1 1 ≠ edge e0 1)
    (h1_2_0 : edge e1 2 ≠ edge e0 2)
    (h1_3 : edge e1 3 = edge e0 3)
    (h2_0_0 : edge e2 0 ≠ edge e0 0)
    (h2_0_1 : edge e2 0 ≠ edge e1 0)
    (h2_1 : edge e2 1 = edge e1 1)
    (h2_2 : edge e2 2 = edge e0 2)
    (h2_3_0 : edge e2 3 ≠ edge e0 3)
    (h3_0 : edge e3 0 = edge e0 0)
    (h3_1_0 : edge e3 1 ≠ edge e0 1)
    (h3_1_1 : edge e3 1 ≠ edge e1 1)
    (h3_2 : edge e3 2 = edge e1 2)
    (h3_3 : edge e3 3 = edge e2 3)
    (h4_0 : edge e4 0 = edge e2 0)
    (h4_1 : edge e4 1 = edge e3 1)
    (h4_2_0 : edge e4 2 ≠ edge e0 2)
    (h4_2_1 : edge e4 2 ≠ edge e1 2)
    (h4_3 : edge e4 3 = edge e0 3)
    (h5_0_0 : edge e5 0 ≠ edge e0 0)
    (h5_0_1 : edge e5 0 ≠ edge e1 0)
    (h5_0_2 : edge e5 0 ≠ edge e2 0)
    (h5_1 : edge e5 1 = edge e1 1)
    (h5_2 : edge e5 2 = edge e1 2)
    (h5_3 : edge e5 3 = edge e0 3)
    : False := by
  obtain ⟨e6,a₀,a₁,a₂⟩ := avoid 0 0 3 (edge e0 0) (edge e2 0) (edge e0 3)
  have m0 := meet e6 e0
  have m1 := meet e6 e1
  have m2 := meet e6 e2
  have m3 := meet e6 e3
  have m4 := meet e6 e4
  have m5 := meet e6 e5
  clear meet avoid
  grind only

private theorem ryserCase23 {m E : ℕ} (edge : Fin E → Fin 4 → Fin m) (meet : Meets edge) (avoid : Avoids edge) (e0 e1 e2 e3 e4 : Fin E)
    (h1_0_0 : edge e1 0 ≠ edge e0 0)
    (h1_1_0 : edge e1 1 ≠ edge e0 1)
    (h1_2_0 : edge e1 2 ≠ edge e0 2)
    (h1_3 : edge e1 3 = edge e0 3)
    (h2_0_0 : edge e2 0 ≠ edge e0 0)
    (h2_0_1 : edge e2 0 ≠ edge e1 0)
    (h2_1 : edge e2 1 = edge e1 1)
    (h2_2 : edge e2 2 = edge e0 2)
    (h2_3_0 : edge e2 3 ≠ edge e0 3)
    (h3_0 : edge e3 0 = edge e0 0)
    (h3_1_0 : edge e3 1 ≠ edge e0 1)
    (h3_1_1 : edge e3 1 ≠ edge e1 1)
    (h3_2 : edge e3 2 = edge e1 2)
    (h3_3 : edge e3 3 = edge e2 3)
    (h4_0 : edge e4 0 = edge e2 0)
    (h4_1 : edge e4 1 = edge e3 1)
    (h4_2_0 : edge e4 2 ≠ edge e0 2)
    (h4_2_1 : edge e4 2 ≠ edge e1 2)
    (h4_3 : edge e4 3 = edge e0 3)
    : False := by
  obtain ⟨e5,a₀,a₁,a₂⟩ := avoid 0 0 0 (edge e0 0) (edge e1 0) (edge e2 0)
  have m0 := meet e5 e0
  have m1 := meet e5 e1
  have m2 := meet e5 e2
  have m3 := meet e5 e3
  have m4 := meet e5 e4
  have denied0 : edge e5 0 ≠ edge e0 0 → edge e5 0 ≠ edge e1 0 → edge e5 0 ≠ edge e2 0 → edge e5 1 = edge e1 1 → edge e5 2 = edge e1 2 → edge e5 3 = edge e0 3 → False :=
    fun h5_0_0 h5_0_1 h5_0_2 h5_1 h5_2 h5_3 => ryserCase24 edge meet avoid e0 e1 e2 e3 e4 e5 h1_0_0 h1_1_0 h1_2_0 h1_3 h2_0_0 h2_0_1 h2_1 h2_2 h2_3_0 h3_0 h3_1_0 h3_1_1 h3_2 h3_3 h4_0 h4_1 h4_2_0 h4_2_1 h4_3 h5_0_0 h5_0_1 h5_0_2 h5_1 h5_2 h5_3
  have denied1 : edge e5 0 ≠ edge e0 0 → edge e5 0 ≠ edge e1 0 → edge e5 0 ≠ edge e2 0 → edge e5 1 = edge e3 1 → edge e5 2 = edge e0 2 → edge e5 3 = edge e0 3 → False :=
    fun h5_0_0 h5_0_1 h5_0_2 h5_1 h5_2 h5_3 => ryserCase25 edge meet avoid e0 e1 e2 e3 e4 e5 h1_0_0 h1_1_0 h1_2_0 h1_3 h2_0_0 h2_0_1 h2_1 h2_2 h2_3_0 h3_0 h3_1_0 h3_1_1 h3_2 h3_3 h4_0 h4_1 h4_2_0 h4_2_1 h4_3 h5_0_0 h5_0_1 h5_0_2 h5_1 h5_2 h5_3
  clear meet avoid
  grind only

private theorem ryserCase22 {m E : ℕ} (edge : Fin E → Fin 4 → Fin m) (meet : Meets edge) (avoid : Avoids edge) (e0 e1 e2 e3 e4 e5 : Fin E)
    (h1_0_0 : edge e1 0 ≠ edge e0 0)
    (h1_1_0 : edge e1 1 ≠ edge e0 1)
    (h1_2_0 : edge e1 2 ≠ edge e0 2)
    (h1_3 : edge e1 3 = edge e0 3)
    (h2_0_0 : edge e2 0 ≠ edge e0 0)
    (h2_0_1 : edge e2 0 ≠ edge e1 0)
    (h2_1 : edge e2 1 = edge e1 1)
    (h2_2 : edge e2 2 = edge e0 2)
    (h2_3_0 : edge e2 3 ≠ edge e0 3)
    (h3_0 : edge e3 0 = edge e0 0)
    (h3_1_0 : edge e3 1 ≠ edge e0 1)
    (h3_1_1 : edge e3 1 ≠ edge e1 1)
    (h3_2 : edge e3 2 = edge e1 2)
    (h3_3 : edge e3 3 = edge e2 3)
    (h4_0 : edge e4 0 = edge e1 0)
    (h4_1 : edge e4 1 = edge e0 1)
    (h4_2_0 : edge e4 2 ≠ edge e0 2)
    (h4_2_1 : edge e4 2 ≠ edge e1 2)
    (h4_3 : edge e4 3 = edge e2 3)
    (h5_0_0 : edge e5 0 ≠ edge e0 0)
    (h5_0_1 : edge e5 0 ≠ edge e1 0)
    (h5_0_2 : edge e5 0 ≠ edge e2 0)
    (h5_1 : edge e5 1 = edge e1 1)
    (h5_2 : edge e5 2 = edge e0 2)
    (h5_3 : edge e5 3 = edge e2 3)
    : False := by
  obtain ⟨e6,a₀,a₁,a₂⟩ := avoid 0 0 3 (edge e0 0) (edge e1 0) (edge e2 3)
  have m0 := meet e6 e0
  have m1 := meet e6 e1
  have m2 := meet e6 e2
  have m3 := meet e6 e3
  have m4 := meet e6 e4
  have m5 := meet e6 e5
  clear meet avoid
  grind only

private theorem ryserCase21 {m E : ℕ} (edge : Fin E → Fin 4 → Fin m) (meet : Meets edge) (avoid : Avoids edge) (e0 e1 e2 e3 e4 e5 : Fin E)
    (h1_0_0 : edge e1 0 ≠ edge e0 0)
    (h1_1_0 : edge e1 1 ≠ edge e0 1)
    (h1_2_0 : edge e1 2 ≠ edge e0 2)
    (h1_3 : edge e1 3 = edge e0 3)
    (h2_0_0 : edge e2 0 ≠ edge e0 0)
    (h2_0_1 : edge e2 0 ≠ edge e1 0)
    (h2_1 : edge e2 1 = edge e1 1)
    (h2_2 : edge e2 2 = edge e0 2)
    (h2_3_0 : edge e2 3 ≠ edge e0 3)
    (h3_0 : edge e3 0 = edge e0 0)
    (h3_1_0 : edge e3 1 ≠ edge e0 1)
    (h3_1_1 : edge e3 1 ≠ edge e1 1)
    (h3_2 : edge e3 2 = edge e1 2)
    (h3_3 : edge e3 3 = edge e2 3)
    (h4_0 : edge e4 0 = edge e1 0)
    (h4_1 : edge e4 1 = edge e0 1)
    (h4_2_0 : edge e4 2 ≠ edge e0 2)
    (h4_2_1 : edge e4 2 ≠ edge e1 2)
    (h4_3 : edge e4 3 = edge e2 3)
    (h5_0_0 : edge e5 0 ≠ edge e0 0)
    (h5_0_1 : edge e5 0 ≠ edge e1 0)
    (h5_0_2 : edge e5 0 ≠ edge e2 0)
    (h5_1 : edge e5 1 = edge e0 1)
    (h5_2 : edge e5 2 = edge e1 2)
    (h5_3 : edge e5 3 = edge e2 3)
    : False := by
  obtain ⟨e6,a₀,a₁,a₂⟩ := avoid 0 2 3 (edge e0 0) (edge e1 2) (edge e2 3)
  have m0 := meet e6 e0
  have m1 := meet e6 e1
  have m2 := meet e6 e2
  have m3 := meet e6 e3
  have m4 := meet e6 e4
  have m5 := meet e6 e5
  clear meet avoid
  grind only

private theorem ryserCase20 {m E : ℕ} (edge : Fin E → Fin 4 → Fin m) (meet : Meets edge) (avoid : Avoids edge) (e0 e1 e2 e3 e4 : Fin E)
    (h1_0_0 : edge e1 0 ≠ edge e0 0)
    (h1_1_0 : edge e1 1 ≠ edge e0 1)
    (h1_2_0 : edge e1 2 ≠ edge e0 2)
    (h1_3 : edge e1 3 = edge e0 3)
    (h2_0_0 : edge e2 0 ≠ edge e0 0)
    (h2_0_1 : edge e2 0 ≠ edge e1 0)
    (h2_1 : edge e2 1 = edge e1 1)
    (h2_2 : edge e2 2 = edge e0 2)
    (h2_3_0 : edge e2 3 ≠ edge e0 3)
    (h3_0 : edge e3 0 = edge e0 0)
    (h3_1_0 : edge e3 1 ≠ edge e0 1)
    (h3_1_1 : edge e3 1 ≠ edge e1 1)
    (h3_2 : edge e3 2 = edge e1 2)
    (h3_3 : edge e3 3 = edge e2 3)
    (h4_0 : edge e4 0 = edge e1 0)
    (h4_1 : edge e4 1 = edge e0 1)
    (h4_2_0 : edge e4 2 ≠ edge e0 2)
    (h4_2_1 : edge e4 2 ≠ edge e1 2)
    (h4_3 : edge e4 3 = edge e2 3)
    : False := by
  obtain ⟨e5,a₀,a₁,a₂⟩ := avoid 0 0 0 (edge e0 0) (edge e1 0) (edge e2 0)
  have m0 := meet e5 e0
  have m1 := meet e5 e1
  have m2 := meet e5 e2
  have m3 := meet e5 e3
  have m4 := meet e5 e4
  have denied0 : edge e5 0 ≠ edge e0 0 → edge e5 0 ≠ edge e1 0 → edge e5 0 ≠ edge e2 0 → edge e5 1 = edge e0 1 → edge e5 2 = edge e1 2 → edge e5 3 = edge e2 3 → False :=
    fun h5_0_0 h5_0_1 h5_0_2 h5_1 h5_2 h5_3 => ryserCase21 edge meet avoid e0 e1 e2 e3 e4 e5 h1_0_0 h1_1_0 h1_2_0 h1_3 h2_0_0 h2_0_1 h2_1 h2_2 h2_3_0 h3_0 h3_1_0 h3_1_1 h3_2 h3_3 h4_0 h4_1 h4_2_0 h4_2_1 h4_3 h5_0_0 h5_0_1 h5_0_2 h5_1 h5_2 h5_3
  have denied1 : edge e5 0 ≠ edge e0 0 → edge e5 0 ≠ edge e1 0 → edge e5 0 ≠ edge e2 0 → edge e5 1 = edge e1 1 → edge e5 2 = edge e0 2 → edge e5 3 = edge e2 3 → False :=
    fun h5_0_0 h5_0_1 h5_0_2 h5_1 h5_2 h5_3 => ryserCase22 edge meet avoid e0 e1 e2 e3 e4 e5 h1_0_0 h1_1_0 h1_2_0 h1_3 h2_0_0 h2_0_1 h2_1 h2_2 h2_3_0 h3_0 h3_1_0 h3_1_1 h3_2 h3_3 h4_0 h4_1 h4_2_0 h4_2_1 h4_3 h5_0_0 h5_0_1 h5_0_2 h5_1 h5_2 h5_3
  clear meet avoid
  grind only

private theorem ryserCase19 {m E : ℕ} (edge : Fin E → Fin 4 → Fin m) (meet : Meets edge) (avoid : Avoids edge) (e0 e1 e2 e3 : Fin E)
    (h1_0_0 : edge e1 0 ≠ edge e0 0)
    (h1_1_0 : edge e1 1 ≠ edge e0 1)
    (h1_2_0 : edge e1 2 ≠ edge e0 2)
    (h1_3 : edge e1 3 = edge e0 3)
    (h2_0_0 : edge e2 0 ≠ edge e0 0)
    (h2_0_1 : edge e2 0 ≠ edge e1 0)
    (h2_1 : edge e2 1 = edge e1 1)
    (h2_2 : edge e2 2 = edge e0 2)
    (h2_3_0 : edge e2 3 ≠ edge e0 3)
    (h3_0 : edge e3 0 = edge e0 0)
    (h3_1_0 : edge e3 1 ≠ edge e0 1)
    (h3_1_1 : edge e3 1 ≠ edge e1 1)
    (h3_2 : edge e3 2 = edge e1 2)
    (h3_3 : edge e3 3 = edge e2 3)
    : False := by
  obtain ⟨e4,a₀,a₁,a₂⟩ := avoid 0 2 2 (edge e0 0) (edge e0 2) (edge e1 2)
  have m0 := meet e4 e0
  have m1 := meet e4 e1
  have m2 := meet e4 e2
  have m3 := meet e4 e3
  have denied0 : edge e4 0 = edge e1 0 → edge e4 1 = edge e0 1 → edge e4 2 ≠ edge e0 2 → edge e4 2 ≠ edge e1 2 → edge e4 3 = edge e2 3 → False :=
    fun h4_0 h4_1 h4_2_0 h4_2_1 h4_3 => ryserCase20 edge meet avoid e0 e1 e2 e3 e4 h1_0_0 h1_1_0 h1_2_0 h1_3 h2_0_0 h2_0_1 h2_1 h2_2 h2_3_0 h3_0 h3_1_0 h3_1_1 h3_2 h3_3 h4_0 h4_1 h4_2_0 h4_2_1 h4_3
  have denied1 : edge e4 0 = edge e2 0 → edge e4 1 = edge e3 1 → edge e4 2 ≠ edge e0 2 → edge e4 2 ≠ edge e1 2 → edge e4 3 = edge e0 3 → False :=
    fun h4_0 h4_1 h4_2_0 h4_2_1 h4_3 => ryserCase23 edge meet avoid e0 e1 e2 e3 e4 h1_0_0 h1_1_0 h1_2_0 h1_3 h2_0_0 h2_0_1 h2_1 h2_2 h2_3_0 h3_0 h3_1_0 h3_1_1 h3_2 h3_3 h4_0 h4_1 h4_2_0 h4_2_1 h4_3
  clear meet avoid
  grind only

private theorem ryserCase18 {m E : ℕ} (edge : Fin E → Fin 4 → Fin m) (meet : Meets edge) (avoid : Avoids edge) (e0 e1 e2 : Fin E)
    (h1_0_0 : edge e1 0 ≠ edge e0 0)
    (h1_1_0 : edge e1 1 ≠ edge e0 1)
    (h1_2_0 : edge e1 2 ≠ edge e0 2)
    (h1_3 : edge e1 3 = edge e0 3)
    (h2_0_0 : edge e2 0 ≠ edge e0 0)
    (h2_0_1 : edge e2 0 ≠ edge e1 0)
    (h2_1 : edge e2 1 = edge e1 1)
    (h2_2 : edge e2 2 = edge e0 2)
    (h2_3_0 : edge e2 3 ≠ edge e0 3)
    : False := by
  obtain ⟨e3,a₀,a₁,a₂⟩ := avoid 1 1 2 (edge e0 1) (edge e1 1) (edge e0 2)
  have m0 := meet e3 e0
  have m1 := meet e3 e1
  have m2 := meet e3 e2
  have denied0 : edge e3 0 = edge e0 0 → edge e3 1 ≠ edge e0 1 → edge e3 1 ≠ edge e1 1 → edge e3 2 = edge e1 2 → edge e3 3 = edge e2 3 → False :=
    fun h3_0 h3_1_0 h3_1_1 h3_2 h3_3 => ryserCase19 edge meet avoid e0 e1 e2 e3 h1_0_0 h1_1_0 h1_2_0 h1_3 h2_0_0 h2_0_1 h2_1 h2_2 h2_3_0 h3_0 h3_1_0 h3_1_1 h3_2 h3_3
  have denied1 : edge e3 0 = edge e2 0 → edge e3 1 ≠ edge e0 1 → edge e3 1 ≠ edge e1 1 → edge e3 2 = edge e1 2 → edge e3 3 = edge e0 3 → False :=
    fun h3_0 h3_1_0 h3_1_1 h3_2 h3_3 => ryserCase26 edge meet avoid e0 e1 e2 e3 h1_0_0 h1_1_0 h1_2_0 h1_3 h2_0_0 h2_0_1 h2_1 h2_2 h2_3_0 h3_0 h3_1_0 h3_1_1 h3_2 h3_3
  have denied2 : edge e3 0 = edge e2 0 → edge e3 1 ≠ edge e0 1 → edge e3 1 ≠ edge e1 1 → edge e3 2 ≠ edge e0 2 → edge e3 2 ≠ edge e1 2 → edge e3 3 = edge e0 3 → False :=
    fun h3_0 h3_1_0 h3_1_1 h3_2_0 h3_2_1 h3_3 => ryserCase27 edge meet avoid e0 e1 e2 e3 h1_0_0 h1_1_0 h1_2_0 h1_3 h2_0_0 h2_0_1 h2_1 h2_2 h2_3_0 h3_0 h3_1_0 h3_1_1 h3_2_0 h3_2_1 h3_3
  clear meet avoid
  grind only

private theorem ryserCase17 {m E : ℕ} (edge : Fin E → Fin 4 → Fin m) (meet : Meets edge) (avoid : Avoids edge) (e0 e1 e2 e3 e4 e5 : Fin E)
    (h1_0_0 : edge e1 0 ≠ edge e0 0)
    (h1_1_0 : edge e1 1 ≠ edge e0 1)
    (h1_2_0 : edge e1 2 ≠ edge e0 2)
    (h1_3 : edge e1 3 = edge e0 3)
    (h2_0_0 : edge e2 0 ≠ edge e0 0)
    (h2_0_1 : edge e2 0 ≠ edge e1 0)
    (h2_1 : edge e2 1 = edge e0 1)
    (h2_2 : edge e2 2 = edge e1 2)
    (h2_3_0 : edge e2 3 ≠ edge e0 3)
    (h3_0 : edge e3 0 = edge e2 0)
    (h3_1_0 : edge e3 1 ≠ edge e0 1)
    (h3_1_1 : edge e3 1 ≠ edge e1 1)
    (h3_2_0 : edge e3 2 ≠ edge e0 2)
    (h3_2_1 : edge e3 2 ≠ edge e1 2)
    (h3_3 : edge e3 3 = edge e0 3)
    (h4_0 : edge e4 0 = edge e1 0)
    (h4_1 : edge e4 1 = edge e3 1)
    (h4_2 : edge e4 2 = edge e0 2)
    (h4_3 : edge e4 3 = edge e2 3)
    (h5_0_0 : edge e5 0 ≠ edge e0 0)
    (h5_0_1 : edge e5 0 ≠ edge e1 0)
    (h5_0_2 : edge e5 0 ≠ edge e2 0)
    (h5_1 : edge e5 1 = edge e3 1)
    (h5_2 : edge e5 2 = edge e1 2)
    (h5_3 : edge e5 3 = edge e0 3)
    : False := by
  obtain ⟨e6,a₀,a₁,a₂⟩ := avoid 0 3 3 (edge e0 0) (edge e0 3) (edge e2 3)
  have m0 := meet e6 e0
  have m1 := meet e6 e1
  have m2 := meet e6 e2
  have m3 := meet e6 e3
  have m4 := meet e6 e4
  have m5 := meet e6 e5
  clear meet avoid
  grind only

private theorem ryserCase16 {m E : ℕ} (edge : Fin E → Fin 4 → Fin m) (meet : Meets edge) (avoid : Avoids edge) (e0 e1 e2 e3 e4 e5 : Fin E)
    (h1_0_0 : edge e1 0 ≠ edge e0 0)
    (h1_1_0 : edge e1 1 ≠ edge e0 1)
    (h1_2_0 : edge e1 2 ≠ edge e0 2)
    (h1_3 : edge e1 3 = edge e0 3)
    (h2_0_0 : edge e2 0 ≠ edge e0 0)
    (h2_0_1 : edge e2 0 ≠ edge e1 0)
    (h2_1 : edge e2 1 = edge e0 1)
    (h2_2 : edge e2 2 = edge e1 2)
    (h2_3_0 : edge e2 3 ≠ edge e0 3)
    (h3_0 : edge e3 0 = edge e2 0)
    (h3_1_0 : edge e3 1 ≠ edge e0 1)
    (h3_1_1 : edge e3 1 ≠ edge e1 1)
    (h3_2_0 : edge e3 2 ≠ edge e0 2)
    (h3_2_1 : edge e3 2 ≠ edge e1 2)
    (h3_3 : edge e3 3 = edge e0 3)
    (h4_0 : edge e4 0 = edge e1 0)
    (h4_1 : edge e4 1 = edge e3 1)
    (h4_2 : edge e4 2 = edge e0 2)
    (h4_3 : edge e4 3 = edge e2 3)
    (h5_0_0 : edge e5 0 ≠ edge e0 0)
    (h5_0_1 : edge e5 0 ≠ edge e1 0)
    (h5_0_2 : edge e5 0 ≠ edge e2 0)
    (h5_1 : edge e5 1 = edge e0 1)
    (h5_2 : edge e5 2 = edge e0 2)
    (h5_3 : edge e5 3 = edge e0 3)
    : False := by
  obtain ⟨e6,a₀,a₁,a₂⟩ := avoid 0 0 3 (edge e1 0) (edge e2 0) (edge e0 3)
  have m0 := meet e6 e0
  have m1 := meet e6 e1
  have m2 := meet e6 e2
  have m3 := meet e6 e3
  have m4 := meet e6 e4
  have m5 := meet e6 e5
  clear meet avoid
  grind only

private theorem ryserCase15 {m E : ℕ} (edge : Fin E → Fin 4 → Fin m) (meet : Meets edge) (avoid : Avoids edge) (e0 e1 e2 e3 e4 : Fin E)
    (h1_0_0 : edge e1 0 ≠ edge e0 0)
    (h1_1_0 : edge e1 1 ≠ edge e0 1)
    (h1_2_0 : edge e1 2 ≠ edge e0 2)
    (h1_3 : edge e1 3 = edge e0 3)
    (h2_0_0 : edge e2 0 ≠ edge e0 0)
    (h2_0_1 : edge e2 0 ≠ edge e1 0)
    (h2_1 : edge e2 1 = edge e0 1)
    (h2_2 : edge e2 2 = edge e1 2)
    (h2_3_0 : edge e2 3 ≠ edge e0 3)
    (h3_0 : edge e3 0 = edge e2 0)
    (h3_1_0 : edge e3 1 ≠ edge e0 1)
    (h3_1_1 : edge e3 1 ≠ edge e1 1)
    (h3_2_0 : edge e3 2 ≠ edge e0 2)
    (h3_2_1 : edge e3 2 ≠ edge e1 2)
    (h3_3 : edge e3 3 = edge e0 3)
    (h4_0 : edge e4 0 = edge e1 0)
    (h4_1 : edge e4 1 = edge e3 1)
    (h4_2 : edge e4 2 = edge e0 2)
    (h4_3 : edge e4 3 = edge e2 3)
    : False := by
  obtain ⟨e5,a₀,a₁,a₂⟩ := avoid 0 0 0 (edge e0 0) (edge e1 0) (edge e2 0)
  have m0 := meet e5 e0
  have m1 := meet e5 e1
  have m2 := meet e5 e2
  have m3 := meet e5 e3
  have m4 := meet e5 e4
  have denied0 : edge e5 0 ≠ edge e0 0 → edge e5 0 ≠ edge e1 0 → edge e5 0 ≠ edge e2 0 → edge e5 1 = edge e0 1 → edge e5 2 = edge e0 2 → edge e5 3 = edge e0 3 → False :=
    fun h5_0_0 h5_0_1 h5_0_2 h5_1 h5_2 h5_3 => ryserCase16 edge meet avoid e0 e1 e2 e3 e4 e5 h1_0_0 h1_1_0 h1_2_0 h1_3 h2_0_0 h2_0_1 h2_1 h2_2 h2_3_0 h3_0 h3_1_0 h3_1_1 h3_2_0 h3_2_1 h3_3 h4_0 h4_1 h4_2 h4_3 h5_0_0 h5_0_1 h5_0_2 h5_1 h5_2 h5_3
  have denied1 : edge e5 0 ≠ edge e0 0 → edge e5 0 ≠ edge e1 0 → edge e5 0 ≠ edge e2 0 → edge e5 1 = edge e3 1 → edge e5 2 = edge e1 2 → edge e5 3 = edge e0 3 → False :=
    fun h5_0_0 h5_0_1 h5_0_2 h5_1 h5_2 h5_3 => ryserCase17 edge meet avoid e0 e1 e2 e3 e4 e5 h1_0_0 h1_1_0 h1_2_0 h1_3 h2_0_0 h2_0_1 h2_1 h2_2 h2_3_0 h3_0 h3_1_0 h3_1_1 h3_2_0 h3_2_1 h3_3 h4_0 h4_1 h4_2 h4_3 h5_0_0 h5_0_1 h5_0_2 h5_1 h5_2 h5_3
  clear meet avoid
  grind only

private theorem ryserCase14 {m E : ℕ} (edge : Fin E → Fin 4 → Fin m) (meet : Meets edge) (avoid : Avoids edge) (e0 e1 e2 e3 e4 e5 : Fin E)
    (h1_0_0 : edge e1 0 ≠ edge e0 0)
    (h1_1_0 : edge e1 1 ≠ edge e0 1)
    (h1_2_0 : edge e1 2 ≠ edge e0 2)
    (h1_3 : edge e1 3 = edge e0 3)
    (h2_0_0 : edge e2 0 ≠ edge e0 0)
    (h2_0_1 : edge e2 0 ≠ edge e1 0)
    (h2_1 : edge e2 1 = edge e0 1)
    (h2_2 : edge e2 2 = edge e1 2)
    (h2_3_0 : edge e2 3 ≠ edge e0 3)
    (h3_0 : edge e3 0 = edge e2 0)
    (h3_1_0 : edge e3 1 ≠ edge e0 1)
    (h3_1_1 : edge e3 1 ≠ edge e1 1)
    (h3_2_0 : edge e3 2 ≠ edge e0 2)
    (h3_2_1 : edge e3 2 ≠ edge e1 2)
    (h3_3 : edge e3 3 = edge e0 3)
    (h4_0 : edge e4 0 = edge e0 0)
    (h4_1 : edge e4 1 = edge e1 1)
    (h4_2 : edge e4 2 = edge e3 2)
    (h4_3 : edge e4 3 = edge e2 3)
    (h5_0_0 : edge e5 0 ≠ edge e0 0)
    (h5_0_1 : edge e5 0 ≠ edge e1 0)
    (h5_0_2 : edge e5 0 ≠ edge e2 0)
    (h5_1 : edge e5 1 = edge e1 1)
    (h5_2 : edge e5 2 = edge e1 2)
    (h5_3 : edge e5 3 = edge e0 3)
    : False := by
  obtain ⟨e6,a₀,a₁,a₂⟩ := avoid 0 0 3 (edge e0 0) (edge e2 0) (edge e0 3)
  have m0 := meet e6 e0
  have m1 := meet e6 e1
  have m2 := meet e6 e2
  have m3 := meet e6 e3
  have m4 := meet e6 e4
  have m5 := meet e6 e5
  clear meet avoid
  grind only

private theorem ryserCase13 {m E : ℕ} (edge : Fin E → Fin 4 → Fin m) (meet : Meets edge) (avoid : Avoids edge) (e0 e1 e2 e3 e4 e5 : Fin E)
    (h1_0_0 : edge e1 0 ≠ edge e0 0)
    (h1_1_0 : edge e1 1 ≠ edge e0 1)
    (h1_2_0 : edge e1 2 ≠ edge e0 2)
    (h1_3 : edge e1 3 = edge e0 3)
    (h2_0_0 : edge e2 0 ≠ edge e0 0)
    (h2_0_1 : edge e2 0 ≠ edge e1 0)
    (h2_1 : edge e2 1 = edge e0 1)
    (h2_2 : edge e2 2 = edge e1 2)
    (h2_3_0 : edge e2 3 ≠ edge e0 3)
    (h3_0 : edge e3 0 = edge e2 0)
    (h3_1_0 : edge e3 1 ≠ edge e0 1)
    (h3_1_1 : edge e3 1 ≠ edge e1 1)
    (h3_2_0 : edge e3 2 ≠ edge e0 2)
    (h3_2_1 : edge e3 2 ≠ edge e1 2)
    (h3_3 : edge e3 3 = edge e0 3)
    (h4_0 : edge e4 0 = edge e0 0)
    (h4_1 : edge e4 1 = edge e1 1)
    (h4_2 : edge e4 2 = edge e3 2)
    (h4_3 : edge e4 3 = edge e2 3)
    (h5_0_0 : edge e5 0 ≠ edge e0 0)
    (h5_0_1 : edge e5 0 ≠ edge e1 0)
    (h5_0_2 : edge e5 0 ≠ edge e2 0)
    (h5_1 : edge e5 1 = edge e0 1)
    (h5_2 : edge e5 2 = edge e3 2)
    (h5_3 : edge e5 3 = edge e0 3)
    : False := by
  obtain ⟨e6,a₀,a₁,a₂⟩ := avoid 0 1 3 (edge e0 0) (edge e0 1) (edge e0 3)
  have m0 := meet e6 e0
  have m1 := meet e6 e1
  have m2 := meet e6 e2
  have m3 := meet e6 e3
  have m4 := meet e6 e4
  have m5 := meet e6 e5
  clear meet avoid
  grind only

private theorem ryserCase12 {m E : ℕ} (edge : Fin E → Fin 4 → Fin m) (meet : Meets edge) (avoid : Avoids edge) (e0 e1 e2 e3 e4 : Fin E)
    (h1_0_0 : edge e1 0 ≠ edge e0 0)
    (h1_1_0 : edge e1 1 ≠ edge e0 1)
    (h1_2_0 : edge e1 2 ≠ edge e0 2)
    (h1_3 : edge e1 3 = edge e0 3)
    (h2_0_0 : edge e2 0 ≠ edge e0 0)
    (h2_0_1 : edge e2 0 ≠ edge e1 0)
    (h2_1 : edge e2 1 = edge e0 1)
    (h2_2 : edge e2 2 = edge e1 2)
    (h2_3_0 : edge e2 3 ≠ edge e0 3)
    (h3_0 : edge e3 0 = edge e2 0)
    (h3_1_0 : edge e3 1 ≠ edge e0 1)
    (h3_1_1 : edge e3 1 ≠ edge e1 1)
    (h3_2_0 : edge e3 2 ≠ edge e0 2)
    (h3_2_1 : edge e3 2 ≠ edge e1 2)
    (h3_3 : edge e3 3 = edge e0 3)
    (h4_0 : edge e4 0 = edge e0 0)
    (h4_1 : edge e4 1 = edge e1 1)
    (h4_2 : edge e4 2 = edge e3 2)
    (h4_3 : edge e4 3 = edge e2 3)
    : False := by
  obtain ⟨e5,a₀,a₁,a₂⟩ := avoid 0 0 0 (edge e0 0) (edge e1 0) (edge e2 0)
  have m0 := meet e5 e0
  have m1 := meet e5 e1
  have m2 := meet e5 e2
  have m3 := meet e5 e3
  have m4 := meet e5 e4
  have denied0 : edge e5 0 ≠ edge e0 0 → edge e5 0 ≠ edge e1 0 → edge e5 0 ≠ edge e2 0 → edge e5 1 = edge e0 1 → edge e5 2 = edge e3 2 → edge e5 3 = edge e0 3 → False :=
    fun h5_0_0 h5_0_1 h5_0_2 h5_1 h5_2 h5_3 => ryserCase13 edge meet avoid e0 e1 e2 e3 e4 e5 h1_0_0 h1_1_0 h1_2_0 h1_3 h2_0_0 h2_0_1 h2_1 h2_2 h2_3_0 h3_0 h3_1_0 h3_1_1 h3_2_0 h3_2_1 h3_3 h4_0 h4_1 h4_2 h4_3 h5_0_0 h5_0_1 h5_0_2 h5_1 h5_2 h5_3
  have denied1 : edge e5 0 ≠ edge e0 0 → edge e5 0 ≠ edge e1 0 → edge e5 0 ≠ edge e2 0 → edge e5 1 = edge e1 1 → edge e5 2 = edge e1 2 → edge e5 3 = edge e0 3 → False :=
    fun h5_0_0 h5_0_1 h5_0_2 h5_1 h5_2 h5_3 => ryserCase14 edge meet avoid e0 e1 e2 e3 e4 e5 h1_0_0 h1_1_0 h1_2_0 h1_3 h2_0_0 h2_0_1 h2_1 h2_2 h2_3_0 h3_0 h3_1_0 h3_1_1 h3_2_0 h3_2_1 h3_3 h4_0 h4_1 h4_2 h4_3 h5_0_0 h5_0_1 h5_0_2 h5_1 h5_2 h5_3
  clear meet avoid
  grind only

private theorem ryserCase11 {m E : ℕ} (edge : Fin E → Fin 4 → Fin m) (meet : Meets edge) (avoid : Avoids edge) (e0 e1 e2 e3 : Fin E)
    (h1_0_0 : edge e1 0 ≠ edge e0 0)
    (h1_1_0 : edge e1 1 ≠ edge e0 1)
    (h1_2_0 : edge e1 2 ≠ edge e0 2)
    (h1_3 : edge e1 3 = edge e0 3)
    (h2_0_0 : edge e2 0 ≠ edge e0 0)
    (h2_0_1 : edge e2 0 ≠ edge e1 0)
    (h2_1 : edge e2 1 = edge e0 1)
    (h2_2 : edge e2 2 = edge e1 2)
    (h2_3_0 : edge e2 3 ≠ edge e0 3)
    (h3_0 : edge e3 0 = edge e2 0)
    (h3_1_0 : edge e3 1 ≠ edge e0 1)
    (h3_1_1 : edge e3 1 ≠ edge e1 1)
    (h3_2_0 : edge e3 2 ≠ edge e0 2)
    (h3_2_1 : edge e3 2 ≠ edge e1 2)
    (h3_3 : edge e3 3 = edge e0 3)
    : False := by
  obtain ⟨e4,a₀,a₁,a₂⟩ := avoid 0 1 2 (edge e2 0) (edge e0 1) (edge e1 2)
  have m0 := meet e4 e0
  have m1 := meet e4 e1
  have m2 := meet e4 e2
  have m3 := meet e4 e3
  have denied0 : edge e4 0 = edge e0 0 → edge e4 1 = edge e1 1 → edge e4 2 = edge e3 2 → edge e4 3 = edge e2 3 → False :=
    fun h4_0 h4_1 h4_2 h4_3 => ryserCase12 edge meet avoid e0 e1 e2 e3 e4 h1_0_0 h1_1_0 h1_2_0 h1_3 h2_0_0 h2_0_1 h2_1 h2_2 h2_3_0 h3_0 h3_1_0 h3_1_1 h3_2_0 h3_2_1 h3_3 h4_0 h4_1 h4_2 h4_3
  have denied1 : edge e4 0 = edge e1 0 → edge e4 1 = edge e3 1 → edge e4 2 = edge e0 2 → edge e4 3 = edge e2 3 → False :=
    fun h4_0 h4_1 h4_2 h4_3 => ryserCase15 edge meet avoid e0 e1 e2 e3 e4 h1_0_0 h1_1_0 h1_2_0 h1_3 h2_0_0 h2_0_1 h2_1 h2_2 h2_3_0 h3_0 h3_1_0 h3_1_1 h3_2_0 h3_2_1 h3_3 h4_0 h4_1 h4_2 h4_3
  clear meet avoid
  grind only

private theorem ryserCase10 {m E : ℕ} (edge : Fin E → Fin 4 → Fin m) (meet : Meets edge) (avoid : Avoids edge) (e0 e1 e2 e3 : Fin E)
    (h1_0_0 : edge e1 0 ≠ edge e0 0)
    (h1_1_0 : edge e1 1 ≠ edge e0 1)
    (h1_2_0 : edge e1 2 ≠ edge e0 2)
    (h1_3 : edge e1 3 = edge e0 3)
    (h2_0_0 : edge e2 0 ≠ edge e0 0)
    (h2_0_1 : edge e2 0 ≠ edge e1 0)
    (h2_1 : edge e2 1 = edge e0 1)
    (h2_2 : edge e2 2 = edge e1 2)
    (h2_3_0 : edge e2 3 ≠ edge e0 3)
    (h3_0 : edge e3 0 = edge e2 0)
    (h3_1_0 : edge e3 1 ≠ edge e0 1)
    (h3_1_1 : edge e3 1 ≠ edge e1 1)
    (h3_2 : edge e3 2 = edge e0 2)
    (h3_3 : edge e3 3 = edge e0 3)
    : False := by
  obtain ⟨e4,a₀,a₁,a₂⟩ := avoid 2 2 3 (edge e0 2) (edge e1 2) (edge e0 3)
  have m0 := meet e4 e0
  have m1 := meet e4 e1
  have m2 := meet e4 e2
  have m3 := meet e4 e3
  clear meet avoid
  grind only

private theorem ryserCase9 {m E : ℕ} (edge : Fin E → Fin 4 → Fin m) (meet : Meets edge) (avoid : Avoids edge) (e0 e1 e2 e3 e4 e5 : Fin E)
    (h1_0_0 : edge e1 0 ≠ edge e0 0)
    (h1_1_0 : edge e1 1 ≠ edge e0 1)
    (h1_2_0 : edge e1 2 ≠ edge e0 2)
    (h1_3 : edge e1 3 = edge e0 3)
    (h2_0_0 : edge e2 0 ≠ edge e0 0)
    (h2_0_1 : edge e2 0 ≠ edge e1 0)
    (h2_1 : edge e2 1 = edge e0 1)
    (h2_2 : edge e2 2 = edge e1 2)
    (h2_3_0 : edge e2 3 ≠ edge e0 3)
    (h3_0 : edge e3 0 = edge e1 0)
    (h3_1_0 : edge e3 1 ≠ edge e0 1)
    (h3_1_1 : edge e3 1 ≠ edge e1 1)
    (h3_2 : edge e3 2 = edge e0 2)
    (h3_3 : edge e3 3 = edge e2 3)
    (h4_0 : edge e4 0 = edge e2 0)
    (h4_1 : edge e4 1 = edge e3 1)
    (h4_2_0 : edge e4 2 ≠ edge e0 2)
    (h4_2_1 : edge e4 2 ≠ edge e1 2)
    (h4_3 : edge e4 3 = edge e0 3)
    (h5_0_0 : edge e5 0 ≠ edge e0 0)
    (h5_0_1 : edge e5 0 ≠ edge e1 0)
    (h5_0_2 : edge e5 0 ≠ edge e2 0)
    (h5_1 : edge e5 1 = edge e3 1)
    (h5_2 : edge e5 2 = edge e1 2)
    (h5_3 : edge e5 3 = edge e0 3)
    : False := by
  obtain ⟨e6,a₀,a₁,a₂⟩ := avoid 0 3 3 (edge e0 0) (edge e0 3) (edge e2 3)
  have m0 := meet e6 e0
  have m1 := meet e6 e1
  have m2 := meet e6 e2
  have m3 := meet e6 e3
  have m4 := meet e6 e4
  have m5 := meet e6 e5
  clear meet avoid
  grind only

private theorem ryserCase8 {m E : ℕ} (edge : Fin E → Fin 4 → Fin m) (meet : Meets edge) (avoid : Avoids edge) (e0 e1 e2 e3 e4 e5 : Fin E)
    (h1_0_0 : edge e1 0 ≠ edge e0 0)
    (h1_1_0 : edge e1 1 ≠ edge e0 1)
    (h1_2_0 : edge e1 2 ≠ edge e0 2)
    (h1_3 : edge e1 3 = edge e0 3)
    (h2_0_0 : edge e2 0 ≠ edge e0 0)
    (h2_0_1 : edge e2 0 ≠ edge e1 0)
    (h2_1 : edge e2 1 = edge e0 1)
    (h2_2 : edge e2 2 = edge e1 2)
    (h2_3_0 : edge e2 3 ≠ edge e0 3)
    (h3_0 : edge e3 0 = edge e1 0)
    (h3_1_0 : edge e3 1 ≠ edge e0 1)
    (h3_1_1 : edge e3 1 ≠ edge e1 1)
    (h3_2 : edge e3 2 = edge e0 2)
    (h3_3 : edge e3 3 = edge e2 3)
    (h4_0 : edge e4 0 = edge e2 0)
    (h4_1 : edge e4 1 = edge e3 1)
    (h4_2_0 : edge e4 2 ≠ edge e0 2)
    (h4_2_1 : edge e4 2 ≠ edge e1 2)
    (h4_3 : edge e4 3 = edge e0 3)
    (h5_0_0 : edge e5 0 ≠ edge e0 0)
    (h5_0_1 : edge e5 0 ≠ edge e1 0)
    (h5_0_2 : edge e5 0 ≠ edge e2 0)
    (h5_1 : edge e5 1 = edge e0 1)
    (h5_2 : edge e5 2 = edge e0 2)
    (h5_3 : edge e5 3 = edge e0 3)
    : False := by
  obtain ⟨e6,a₀,a₁,a₂⟩ := avoid 0 0 3 (edge e1 0) (edge e2 0) (edge e0 3)
  have m0 := meet e6 e0
  have m1 := meet e6 e1
  have m2 := meet e6 e2
  have m3 := meet e6 e3
  have m4 := meet e6 e4
  have m5 := meet e6 e5
  clear meet avoid
  grind only

private theorem ryserCase7 {m E : ℕ} (edge : Fin E → Fin 4 → Fin m) (meet : Meets edge) (avoid : Avoids edge) (e0 e1 e2 e3 e4 : Fin E)
    (h1_0_0 : edge e1 0 ≠ edge e0 0)
    (h1_1_0 : edge e1 1 ≠ edge e0 1)
    (h1_2_0 : edge e1 2 ≠ edge e0 2)
    (h1_3 : edge e1 3 = edge e0 3)
    (h2_0_0 : edge e2 0 ≠ edge e0 0)
    (h2_0_1 : edge e2 0 ≠ edge e1 0)
    (h2_1 : edge e2 1 = edge e0 1)
    (h2_2 : edge e2 2 = edge e1 2)
    (h2_3_0 : edge e2 3 ≠ edge e0 3)
    (h3_0 : edge e3 0 = edge e1 0)
    (h3_1_0 : edge e3 1 ≠ edge e0 1)
    (h3_1_1 : edge e3 1 ≠ edge e1 1)
    (h3_2 : edge e3 2 = edge e0 2)
    (h3_3 : edge e3 3 = edge e2 3)
    (h4_0 : edge e4 0 = edge e2 0)
    (h4_1 : edge e4 1 = edge e3 1)
    (h4_2_0 : edge e4 2 ≠ edge e0 2)
    (h4_2_1 : edge e4 2 ≠ edge e1 2)
    (h4_3 : edge e4 3 = edge e0 3)
    : False := by
  obtain ⟨e5,a₀,a₁,a₂⟩ := avoid 0 0 0 (edge e0 0) (edge e1 0) (edge e2 0)
  have m0 := meet e5 e0
  have m1 := meet e5 e1
  have m2 := meet e5 e2
  have m3 := meet e5 e3
  have m4 := meet e5 e4
  have denied0 : edge e5 0 ≠ edge e0 0 → edge e5 0 ≠ edge e1 0 → edge e5 0 ≠ edge e2 0 → edge e5 1 = edge e0 1 → edge e5 2 = edge e0 2 → edge e5 3 = edge e0 3 → False :=
    fun h5_0_0 h5_0_1 h5_0_2 h5_1 h5_2 h5_3 => ryserCase8 edge meet avoid e0 e1 e2 e3 e4 e5 h1_0_0 h1_1_0 h1_2_0 h1_3 h2_0_0 h2_0_1 h2_1 h2_2 h2_3_0 h3_0 h3_1_0 h3_1_1 h3_2 h3_3 h4_0 h4_1 h4_2_0 h4_2_1 h4_3 h5_0_0 h5_0_1 h5_0_2 h5_1 h5_2 h5_3
  have denied1 : edge e5 0 ≠ edge e0 0 → edge e5 0 ≠ edge e1 0 → edge e5 0 ≠ edge e2 0 → edge e5 1 = edge e3 1 → edge e5 2 = edge e1 2 → edge e5 3 = edge e0 3 → False :=
    fun h5_0_0 h5_0_1 h5_0_2 h5_1 h5_2 h5_3 => ryserCase9 edge meet avoid e0 e1 e2 e3 e4 e5 h1_0_0 h1_1_0 h1_2_0 h1_3 h2_0_0 h2_0_1 h2_1 h2_2 h2_3_0 h3_0 h3_1_0 h3_1_1 h3_2 h3_3 h4_0 h4_1 h4_2_0 h4_2_1 h4_3 h5_0_0 h5_0_1 h5_0_2 h5_1 h5_2 h5_3
  clear meet avoid
  grind only

private theorem ryserCase6 {m E : ℕ} (edge : Fin E → Fin 4 → Fin m) (meet : Meets edge) (avoid : Avoids edge) (e0 e1 e2 e3 e4 e5 : Fin E)
    (h1_0_0 : edge e1 0 ≠ edge e0 0)
    (h1_1_0 : edge e1 1 ≠ edge e0 1)
    (h1_2_0 : edge e1 2 ≠ edge e0 2)
    (h1_3 : edge e1 3 = edge e0 3)
    (h2_0_0 : edge e2 0 ≠ edge e0 0)
    (h2_0_1 : edge e2 0 ≠ edge e1 0)
    (h2_1 : edge e2 1 = edge e0 1)
    (h2_2 : edge e2 2 = edge e1 2)
    (h2_3_0 : edge e2 3 ≠ edge e0 3)
    (h3_0 : edge e3 0 = edge e1 0)
    (h3_1_0 : edge e3 1 ≠ edge e0 1)
    (h3_1_1 : edge e3 1 ≠ edge e1 1)
    (h3_2 : edge e3 2 = edge e0 2)
    (h3_3 : edge e3 3 = edge e2 3)
    (h4_0 : edge e4 0 = edge e0 0)
    (h4_1 : edge e4 1 = edge e1 1)
    (h4_2_0 : edge e4 2 ≠ edge e0 2)
    (h4_2_1 : edge e4 2 ≠ edge e1 2)
    (h4_3 : edge e4 3 = edge e2 3)
    (h5_0_0 : edge e5 0 ≠ edge e0 0)
    (h5_0_1 : edge e5 0 ≠ edge e1 0)
    (h5_0_2 : edge e5 0 ≠ edge e2 0)
    (h5_1 : edge e5 1 = edge e1 1)
    (h5_2 : edge e5 2 = edge e0 2)
    (h5_3 : edge e5 3 = edge e2 3)
    : False := by
  obtain ⟨e6,a₀,a₁,a₂⟩ := avoid 0 1 3 (edge e0 0) (edge e1 1) (edge e2 3)
  have m0 := meet e6 e0
  have m1 := meet e6 e1
  have m2 := meet e6 e2
  have m3 := meet e6 e3
  have m4 := meet e6 e4
  have m5 := meet e6 e5
  clear meet avoid
  grind only

private theorem ryserCase5 {m E : ℕ} (edge : Fin E → Fin 4 → Fin m) (meet : Meets edge) (avoid : Avoids edge) (e0 e1 e2 e3 e4 e5 : Fin E)
    (h1_0_0 : edge e1 0 ≠ edge e0 0)
    (h1_1_0 : edge e1 1 ≠ edge e0 1)
    (h1_2_0 : edge e1 2 ≠ edge e0 2)
    (h1_3 : edge e1 3 = edge e0 3)
    (h2_0_0 : edge e2 0 ≠ edge e0 0)
    (h2_0_1 : edge e2 0 ≠ edge e1 0)
    (h2_1 : edge e2 1 = edge e0 1)
    (h2_2 : edge e2 2 = edge e1 2)
    (h2_3_0 : edge e2 3 ≠ edge e0 3)
    (h3_0 : edge e3 0 = edge e1 0)
    (h3_1_0 : edge e3 1 ≠ edge e0 1)
    (h3_1_1 : edge e3 1 ≠ edge e1 1)
    (h3_2 : edge e3 2 = edge e0 2)
    (h3_3 : edge e3 3 = edge e2 3)
    (h4_0 : edge e4 0 = edge e0 0)
    (h4_1 : edge e4 1 = edge e1 1)
    (h4_2_0 : edge e4 2 ≠ edge e0 2)
    (h4_2_1 : edge e4 2 ≠ edge e1 2)
    (h4_3 : edge e4 3 = edge e2 3)
    (h5_0_0 : edge e5 0 ≠ edge e0 0)
    (h5_0_1 : edge e5 0 ≠ edge e1 0)
    (h5_0_2 : edge e5 0 ≠ edge e2 0)
    (h5_1 : edge e5 1 = edge e0 1)
    (h5_2 : edge e5 2 = edge e1 2)
    (h5_3 : edge e5 3 = edge e2 3)
    : False := by
  obtain ⟨e6,a₀,a₁,a₂⟩ := avoid 0 0 3 (edge e0 0) (edge e1 0) (edge e2 3)
  have m0 := meet e6 e0
  have m1 := meet e6 e1
  have m2 := meet e6 e2
  have m3 := meet e6 e3
  have m4 := meet e6 e4
  have m5 := meet e6 e5
  clear meet avoid
  grind only

private theorem ryserCase4 {m E : ℕ} (edge : Fin E → Fin 4 → Fin m) (meet : Meets edge) (avoid : Avoids edge) (e0 e1 e2 e3 e4 : Fin E)
    (h1_0_0 : edge e1 0 ≠ edge e0 0)
    (h1_1_0 : edge e1 1 ≠ edge e0 1)
    (h1_2_0 : edge e1 2 ≠ edge e0 2)
    (h1_3 : edge e1 3 = edge e0 3)
    (h2_0_0 : edge e2 0 ≠ edge e0 0)
    (h2_0_1 : edge e2 0 ≠ edge e1 0)
    (h2_1 : edge e2 1 = edge e0 1)
    (h2_2 : edge e2 2 = edge e1 2)
    (h2_3_0 : edge e2 3 ≠ edge e0 3)
    (h3_0 : edge e3 0 = edge e1 0)
    (h3_1_0 : edge e3 1 ≠ edge e0 1)
    (h3_1_1 : edge e3 1 ≠ edge e1 1)
    (h3_2 : edge e3 2 = edge e0 2)
    (h3_3 : edge e3 3 = edge e2 3)
    (h4_0 : edge e4 0 = edge e0 0)
    (h4_1 : edge e4 1 = edge e1 1)
    (h4_2_0 : edge e4 2 ≠ edge e0 2)
    (h4_2_1 : edge e4 2 ≠ edge e1 2)
    (h4_3 : edge e4 3 = edge e2 3)
    : False := by
  obtain ⟨e5,a₀,a₁,a₂⟩ := avoid 0 0 0 (edge e0 0) (edge e1 0) (edge e2 0)
  have m0 := meet e5 e0
  have m1 := meet e5 e1
  have m2 := meet e5 e2
  have m3 := meet e5 e3
  have m4 := meet e5 e4
  have denied0 : edge e5 0 ≠ edge e0 0 → edge e5 0 ≠ edge e1 0 → edge e5 0 ≠ edge e2 0 → edge e5 1 = edge e0 1 → edge e5 2 = edge e1 2 → edge e5 3 = edge e2 3 → False :=
    fun h5_0_0 h5_0_1 h5_0_2 h5_1 h5_2 h5_3 => ryserCase5 edge meet avoid e0 e1 e2 e3 e4 e5 h1_0_0 h1_1_0 h1_2_0 h1_3 h2_0_0 h2_0_1 h2_1 h2_2 h2_3_0 h3_0 h3_1_0 h3_1_1 h3_2 h3_3 h4_0 h4_1 h4_2_0 h4_2_1 h4_3 h5_0_0 h5_0_1 h5_0_2 h5_1 h5_2 h5_3
  have denied1 : edge e5 0 ≠ edge e0 0 → edge e5 0 ≠ edge e1 0 → edge e5 0 ≠ edge e2 0 → edge e5 1 = edge e1 1 → edge e5 2 = edge e0 2 → edge e5 3 = edge e2 3 → False :=
    fun h5_0_0 h5_0_1 h5_0_2 h5_1 h5_2 h5_3 => ryserCase6 edge meet avoid e0 e1 e2 e3 e4 e5 h1_0_0 h1_1_0 h1_2_0 h1_3 h2_0_0 h2_0_1 h2_1 h2_2 h2_3_0 h3_0 h3_1_0 h3_1_1 h3_2 h3_3 h4_0 h4_1 h4_2_0 h4_2_1 h4_3 h5_0_0 h5_0_1 h5_0_2 h5_1 h5_2 h5_3
  clear meet avoid
  grind only

private theorem ryserCase3 {m E : ℕ} (edge : Fin E → Fin 4 → Fin m) (meet : Meets edge) (avoid : Avoids edge) (e0 e1 e2 e3 : Fin E)
    (h1_0_0 : edge e1 0 ≠ edge e0 0)
    (h1_1_0 : edge e1 1 ≠ edge e0 1)
    (h1_2_0 : edge e1 2 ≠ edge e0 2)
    (h1_3 : edge e1 3 = edge e0 3)
    (h2_0_0 : edge e2 0 ≠ edge e0 0)
    (h2_0_1 : edge e2 0 ≠ edge e1 0)
    (h2_1 : edge e2 1 = edge e0 1)
    (h2_2 : edge e2 2 = edge e1 2)
    (h2_3_0 : edge e2 3 ≠ edge e0 3)
    (h3_0 : edge e3 0 = edge e1 0)
    (h3_1_0 : edge e3 1 ≠ edge e0 1)
    (h3_1_1 : edge e3 1 ≠ edge e1 1)
    (h3_2 : edge e3 2 = edge e0 2)
    (h3_3 : edge e3 3 = edge e2 3)
    : False := by
  obtain ⟨e4,a₀,a₁,a₂⟩ := avoid 0 2 2 (edge e1 0) (edge e0 2) (edge e1 2)
  have m0 := meet e4 e0
  have m1 := meet e4 e1
  have m2 := meet e4 e2
  have m3 := meet e4 e3
  have denied0 : edge e4 0 = edge e0 0 → edge e4 1 = edge e1 1 → edge e4 2 ≠ edge e0 2 → edge e4 2 ≠ edge e1 2 → edge e4 3 = edge e2 3 → False :=
    fun h4_0 h4_1 h4_2_0 h4_2_1 h4_3 => ryserCase4 edge meet avoid e0 e1 e2 e3 e4 h1_0_0 h1_1_0 h1_2_0 h1_3 h2_0_0 h2_0_1 h2_1 h2_2 h2_3_0 h3_0 h3_1_0 h3_1_1 h3_2 h3_3 h4_0 h4_1 h4_2_0 h4_2_1 h4_3
  have denied1 : edge e4 0 = edge e2 0 → edge e4 1 = edge e3 1 → edge e4 2 ≠ edge e0 2 → edge e4 2 ≠ edge e1 2 → edge e4 3 = edge e0 3 → False :=
    fun h4_0 h4_1 h4_2_0 h4_2_1 h4_3 => ryserCase7 edge meet avoid e0 e1 e2 e3 e4 h1_0_0 h1_1_0 h1_2_0 h1_3 h2_0_0 h2_0_1 h2_1 h2_2 h2_3_0 h3_0 h3_1_0 h3_1_1 h3_2 h3_3 h4_0 h4_1 h4_2_0 h4_2_1 h4_3
  clear meet avoid
  grind only

private theorem ryserCase2 {m E : ℕ} (edge : Fin E → Fin 4 → Fin m) (meet : Meets edge) (avoid : Avoids edge) (e0 e1 e2 : Fin E)
    (h1_0_0 : edge e1 0 ≠ edge e0 0)
    (h1_1_0 : edge e1 1 ≠ edge e0 1)
    (h1_2_0 : edge e1 2 ≠ edge e0 2)
    (h1_3 : edge e1 3 = edge e0 3)
    (h2_0_0 : edge e2 0 ≠ edge e0 0)
    (h2_0_1 : edge e2 0 ≠ edge e1 0)
    (h2_1 : edge e2 1 = edge e0 1)
    (h2_2 : edge e2 2 = edge e1 2)
    (h2_3_0 : edge e2 3 ≠ edge e0 3)
    : False := by
  obtain ⟨e3,a₀,a₁,a₂⟩ := avoid 1 1 2 (edge e0 1) (edge e1 1) (edge e1 2)
  have m0 := meet e3 e0
  have m1 := meet e3 e1
  have m2 := meet e3 e2
  have denied0 : edge e3 0 = edge e1 0 → edge e3 1 ≠ edge e0 1 → edge e3 1 ≠ edge e1 1 → edge e3 2 = edge e0 2 → edge e3 3 = edge e2 3 → False :=
    fun h3_0 h3_1_0 h3_1_1 h3_2 h3_3 => ryserCase3 edge meet avoid e0 e1 e2 e3 h1_0_0 h1_1_0 h1_2_0 h1_3 h2_0_0 h2_0_1 h2_1 h2_2 h2_3_0 h3_0 h3_1_0 h3_1_1 h3_2 h3_3
  have denied1 : edge e3 0 = edge e2 0 → edge e3 1 ≠ edge e0 1 → edge e3 1 ≠ edge e1 1 → edge e3 2 = edge e0 2 → edge e3 3 = edge e0 3 → False :=
    fun h3_0 h3_1_0 h3_1_1 h3_2 h3_3 => ryserCase10 edge meet avoid e0 e1 e2 e3 h1_0_0 h1_1_0 h1_2_0 h1_3 h2_0_0 h2_0_1 h2_1 h2_2 h2_3_0 h3_0 h3_1_0 h3_1_1 h3_2 h3_3
  have denied2 : edge e3 0 = edge e2 0 → edge e3 1 ≠ edge e0 1 → edge e3 1 ≠ edge e1 1 → edge e3 2 ≠ edge e0 2 → edge e3 2 ≠ edge e1 2 → edge e3 3 = edge e0 3 → False :=
    fun h3_0 h3_1_0 h3_1_1 h3_2_0 h3_2_1 h3_3 => ryserCase11 edge meet avoid e0 e1 e2 e3 h1_0_0 h1_1_0 h1_2_0 h1_3 h2_0_0 h2_0_1 h2_1 h2_2 h2_3_0 h3_0 h3_1_0 h3_1_1 h3_2_0 h3_2_1 h3_3
  clear meet avoid
  grind only

private theorem ryserCase1 {m E : ℕ} (edge : Fin E → Fin 4 → Fin m) (meet : Meets edge) (avoid : Avoids edge) (e0 e1 : Fin E)
    (h1_0_0 : edge e1 0 ≠ edge e0 0)
    (h1_1_0 : edge e1 1 ≠ edge e0 1)
    (h1_2_0 : edge e1 2 ≠ edge e0 2)
    (h1_3 : edge e1 3 = edge e0 3)
    : False := by
  obtain ⟨e2,a₀,a₁,a₂⟩ := avoid 0 0 3 (edge e0 0) (edge e1 0) (edge e0 3)
  have m0 := meet e2 e0
  have m1 := meet e2 e1
  have denied0 : edge e2 0 ≠ edge e0 0 → edge e2 0 ≠ edge e1 0 → edge e2 1 = edge e0 1 → edge e2 2 = edge e1 2 → edge e2 3 ≠ edge e0 3 → False :=
    fun h2_0_0 h2_0_1 h2_1 h2_2 h2_3_0 => ryserCase2 edge meet avoid e0 e1 e2 h1_0_0 h1_1_0 h1_2_0 h1_3 h2_0_0 h2_0_1 h2_1 h2_2 h2_3_0
  have denied1 : edge e2 0 ≠ edge e0 0 → edge e2 0 ≠ edge e1 0 → edge e2 1 = edge e1 1 → edge e2 2 = edge e0 2 → edge e2 3 ≠ edge e0 3 → False :=
    fun h2_0_0 h2_0_1 h2_1 h2_2 h2_3_0 => ryserCase18 edge meet avoid e0 e1 e2 h1_0_0 h1_1_0 h1_2_0 h1_3 h2_0_0 h2_0_1 h2_1 h2_2 h2_3_0
  clear meet avoid
  grind only

private theorem ryserCase0 {m E : ℕ} (edge : Fin E → Fin 4 → Fin m) (meet : Meets edge) (avoid : Avoids edge) (e0 : Fin E)
    : False := by
  obtain ⟨e1,a₀,a₁,a₂⟩ := avoid 0 1 2 (edge e0 0) (edge e0 1) (edge e0 2)
  have m0 := meet e1 e0
  have denied0 : edge e1 0 ≠ edge e0 0 → edge e1 1 ≠ edge e0 1 → edge e1 2 ≠ edge e0 2 → edge e1 3 = edge e0 3 → False :=
    fun h1_0_0 h1_1_0 h1_2_0 h1_3 => ryserCase1 edge meet avoid e0 e1 h1_0_0 h1_1_0 h1_2_0 h1_3
  clear meet avoid
  grind only
theorem target_bound : RyserR4IntersectingTransversalCapBound (3) := by
  intro m E edge hE hmeet
  classical
  have meet : Meets edge := by
    intro e f
    obtain ⟨p,hp⟩ := hmeet e f
    fin_cases p <;> tauto
  by_contra h
  have avoid : Avoids edge := by
    intro i j l x y z
    by_contra! hb
    apply h
    apply coverOfThree edge i j l x y z
    intro e
    by_cases hx : edge e i=x
    · exact Or.inl hx
    by_cases hy : edge e j=y
    · exact Or.inr (Or.inl hy)
    exact Or.inr (Or.inr (hb e hx hy))
  exact ryserCase0 edge meet avoid ⟨0,hE⟩
end SharpBounds

#print axioms SharpBounds.target_bound
