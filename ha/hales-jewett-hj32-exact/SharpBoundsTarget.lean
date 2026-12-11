import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.List.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

open scoped Classical

namespace SharpBounds

/-- Modular Non-Mathlib Landmark Constant — Exact 2-Color Ternary Hales–Jewett Number (HJ(3, 2) = C = 4) (`hales-jewett-hj32-exact`):
    Exact Hales–Jewett number HJ(3, 2) = 4: every 2-coloring of {0,1,2}^4 has a monochromatic combinatorial line, while {0,1,2}^3 does not. -/
def target_pred (C : ℝ) : Prop :=
  0 < C ∧ ∀ (χ : (Fin 4 → Fin 3) → Bool),
    (4 : ℝ) ≤ C ∧ ∃ (w : Fin 4 → Option (Fin 3)),
      (∃ i, w i = none) ∧
      χ (fun i => (w i).getD 0) = χ (fun i => (w i).getD 1) ∧
      χ (fun i => (w i).getD 1) = χ (fun i => (w i).getD 2)

end SharpBounds

namespace SharpBounds
private def ternaryWord (n : ℕ) (i : Fin 4) : Fin 3 :=
  ⟨((n - 1) / 3 ^ i.val) % 3, Nat.mod_lt _ (by decide)⟩

private def linePattern (n : ℕ) (i : Fin 4) : Option (Fin 3) :=
  let d := (n / 4 ^ i.val) % 4
  if d = 3 then none else some ⟨d % 3, Nat.mod_lt _ (by decide)⟩

private abbrev Coloring := (Fin 4 → Fin 3) → Bool

private def colorAt (χ : Coloring) (n : ℕ) : Bool := χ (ternaryWord n)

private def Avoids (χ : Coloring) : Prop :=
  ∀ w : Fin 4 → Option (Fin 3), (∃ i, w i = none) →
    ¬ (χ (fun i => (w i).getD 0) = χ (fun i => (w i).getD 1) ∧
      χ (fun i => (w i).getD 1) = χ (fun i => (w i).getD 2))

private abbrev Lit := Bool × ℕ

private def Clause (c : ℕ → Bool) (xs : List Lit) : Prop :=
  ∃ l ∈ xs, c l.2 = l.1

private theorem splitColors (c : ℕ → Bool) (x y z : ℕ)
    (h : ¬ (c x = c y ∧ c y = c z)) :
    Clause c [(true,x),(true,y),(true,z)] ∧
      Clause c [(false,x),(false,y),(false,z)] := by
  cases hx : c x <;> cases hy : c y <;> cases hz : c z <;> simp_all [Clause]

private theorem initialPair (χ : Coloring) (h : Avoids χ) (w x y z : ℕ)
    (hw : ∃ i, linePattern w i = none)
    (ex : (fun i => (linePattern w i).getD 0) = ternaryWord x)
    (ey : (fun i => (linePattern w i).getD 1) = ternaryWord y)
    (ez : (fun i => (linePattern w i).getD 2) = ternaryWord z) :
    Clause (colorAt χ) [(true,x),(true,y),(true,z)] ∧
      Clause (colorAt χ) [(false,x),(false,y),(false,z)] := by
  apply splitColors
  simpa only [ex,ey,ez,colorAt] using h (linePattern w) hw

private theorem resolution {c : ℕ → Bool} {a b out : List Lit}
    (p : ℕ) (ha : Clause c a) (hb : Clause c b)
    (ok : (a.all (fun l => l == (true,p) || out.contains l) &&
           b.all (fun l => l == (false,p) || out.contains l)) = true) : Clause c out := by
  simp only [Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, beq_iff_eq,
    List.contains_iff_mem] at ok
  cases hp : c p
  · obtain ⟨l,hl,hc⟩ := ha
    rcases ok.1 l hl with h | h
    · subst l
      simp [hp] at hc
    · exact ⟨l,h,hc⟩
  · obtain ⟨l,hl,hc⟩ := hb
    rcases ok.2 l hl with h | h
    · subst l
      simp [hp] at hc
    · exact ⟨l,h,hc⟩

private theorem pair3 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(true,1), (true,2), (true,3)] ∧ Clause (colorAt χ) [(false,1), (false,2), (false,3)] :=
  initialPair χ h 3 1 2 3 ⟨0, by rfl⟩
    (by funext i; fin_cases i <;> rfl)
    (by funext i; fin_cases i <;> rfl)
    (by funext i; fin_cases i <;> rfl)

private theorem pair7 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(true,4), (true,5), (true,6)] ∧ Clause (colorAt χ) [(false,4), (false,5), (false,6)] :=
  initialPair χ h 7 4 5 6 ⟨0, by rfl⟩
    (by funext i; fin_cases i <;> rfl)
    (by funext i; fin_cases i <;> rfl)
    (by funext i; fin_cases i <;> rfl)

private theorem pair11 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(true,7), (true,8), (true,9)] ∧ Clause (colorAt χ) [(false,7), (false,8), (false,9)] :=
  initialPair χ h 11 7 8 9 ⟨0, by rfl⟩
    (by funext i; fin_cases i <;> rfl)
    (by funext i; fin_cases i <;> rfl)
    (by funext i; fin_cases i <;> rfl)

private theorem pair12 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(true,1), (true,4), (true,7)] ∧ Clause (colorAt χ) [(false,1), (false,4), (false,7)] :=
  initialPair χ h 12 1 4 7 ⟨1, by rfl⟩
    (by funext i; fin_cases i <;> rfl)
    (by funext i; fin_cases i <;> rfl)
    (by funext i; fin_cases i <;> rfl)

private theorem pair13 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(true,2), (true,5), (true,8)] ∧ Clause (colorAt χ) [(false,2), (false,5), (false,8)] :=
  initialPair χ h 13 2 5 8 ⟨1, by rfl⟩
    (by funext i; fin_cases i <;> rfl)
    (by funext i; fin_cases i <;> rfl)
    (by funext i; fin_cases i <;> rfl)

private theorem pair14 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(true,3), (true,6), (true,9)] ∧ Clause (colorAt χ) [(false,3), (false,6), (false,9)] :=
  initialPair χ h 14 3 6 9 ⟨1, by rfl⟩
    (by funext i; fin_cases i <;> rfl)
    (by funext i; fin_cases i <;> rfl)
    (by funext i; fin_cases i <;> rfl)

private theorem pair15 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(true,1), (true,5), (true,9)] ∧ Clause (colorAt χ) [(false,1), (false,5), (false,9)] :=
  initialPair χ h 15 1 5 9 ⟨0, by rfl⟩
    (by funext i; fin_cases i <;> rfl)
    (by funext i; fin_cases i <;> rfl)
    (by funext i; fin_cases i <;> rfl)

private theorem pair19 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(true,10), (true,11), (true,12)] ∧ Clause (colorAt χ) [(false,10), (false,11), (false,12)] :=
  initialPair χ h 19 10 11 12 ⟨0, by rfl⟩
    (by funext i; fin_cases i <;> rfl)
    (by funext i; fin_cases i <;> rfl)
    (by funext i; fin_cases i <;> rfl)

private theorem pair23 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(true,13), (true,14), (true,15)] ∧ Clause (colorAt χ) [(false,13), (false,14), (false,15)] :=
  initialPair χ h 23 13 14 15 ⟨0, by rfl⟩
    (by funext i; fin_cases i <;> rfl)
    (by funext i; fin_cases i <;> rfl)
    (by funext i; fin_cases i <;> rfl)

private theorem pair27 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(true,16), (true,17), (true,18)] ∧ Clause (colorAt χ) [(false,16), (false,17), (false,18)] :=
  initialPair χ h 27 16 17 18 ⟨0, by rfl⟩
    (by funext i; fin_cases i <;> rfl)
    (by funext i; fin_cases i <;> rfl)
    (by funext i; fin_cases i <;> rfl)

private theorem pair28 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(true,10), (true,13), (true,16)] ∧ Clause (colorAt χ) [(false,10), (false,13), (false,16)] :=
  initialPair χ h 28 10 13 16 ⟨1, by rfl⟩
    (by funext i; fin_cases i <;> rfl)
    (by funext i; fin_cases i <;> rfl)
    (by funext i; fin_cases i <;> rfl)

private theorem pair29 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(true,11), (true,14), (true,17)] ∧ Clause (colorAt χ) [(false,11), (false,14), (false,17)] :=
  initialPair χ h 29 11 14 17 ⟨1, by rfl⟩
    (by funext i; fin_cases i <;> rfl)
    (by funext i; fin_cases i <;> rfl)
    (by funext i; fin_cases i <;> rfl)

private theorem pair30 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(true,12), (true,15), (true,18)] ∧ Clause (colorAt χ) [(false,12), (false,15), (false,18)] :=
  initialPair χ h 30 12 15 18 ⟨1, by rfl⟩
    (by funext i; fin_cases i <;> rfl)
    (by funext i; fin_cases i <;> rfl)
    (by funext i; fin_cases i <;> rfl)

private theorem pair31 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(true,10), (true,14), (true,18)] ∧ Clause (colorAt χ) [(false,10), (false,14), (false,18)] :=
  initialPair χ h 31 10 14 18 ⟨0, by rfl⟩
    (by funext i; fin_cases i <;> rfl)
    (by funext i; fin_cases i <;> rfl)
    (by funext i; fin_cases i <;> rfl)

private theorem pair35 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(true,19), (true,20), (true,21)] ∧ Clause (colorAt χ) [(false,19), (false,20), (false,21)] :=
  initialPair χ h 35 19 20 21 ⟨0, by rfl⟩
    (by funext i; fin_cases i <;> rfl)
    (by funext i; fin_cases i <;> rfl)
    (by funext i; fin_cases i <;> rfl)

private theorem pair39 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(true,22), (true,23), (true,24)] ∧ Clause (colorAt χ) [(false,22), (false,23), (false,24)] :=
  initialPair χ h 39 22 23 24 ⟨0, by rfl⟩
    (by funext i; fin_cases i <;> rfl)
    (by funext i; fin_cases i <;> rfl)
    (by funext i; fin_cases i <;> rfl)

private theorem pair43 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(true,25), (true,26), (true,27)] ∧ Clause (colorAt χ) [(false,25), (false,26), (false,27)] :=
  initialPair χ h 43 25 26 27 ⟨0, by rfl⟩
    (by funext i; fin_cases i <;> rfl)
    (by funext i; fin_cases i <;> rfl)
    (by funext i; fin_cases i <;> rfl)

private theorem pair44 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(true,19), (true,22), (true,25)] ∧ Clause (colorAt χ) [(false,19), (false,22), (false,25)] :=
  initialPair χ h 44 19 22 25 ⟨1, by rfl⟩
    (by funext i; fin_cases i <;> rfl)
    (by funext i; fin_cases i <;> rfl)
    (by funext i; fin_cases i <;> rfl)

private theorem pair45 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(true,20), (true,23), (true,26)] ∧ Clause (colorAt χ) [(false,20), (false,23), (false,26)] :=
  initialPair χ h 45 20 23 26 ⟨1, by rfl⟩
    (by funext i; fin_cases i <;> rfl)
    (by funext i; fin_cases i <;> rfl)
    (by funext i; fin_cases i <;> rfl)

private theorem pair46 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(true,21), (true,24), (true,27)] ∧ Clause (colorAt χ) [(false,21), (false,24), (false,27)] :=
  initialPair χ h 46 21 24 27 ⟨1, by rfl⟩
    (by funext i; fin_cases i <;> rfl)
    (by funext i; fin_cases i <;> rfl)
    (by funext i; fin_cases i <;> rfl)

private theorem pair47 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(true,19), (true,23), (true,27)] ∧ Clause (colorAt χ) [(false,19), (false,23), (false,27)] :=
  initialPair χ h 47 19 23 27 ⟨0, by rfl⟩
    (by funext i; fin_cases i <;> rfl)
    (by funext i; fin_cases i <;> rfl)
    (by funext i; fin_cases i <;> rfl)

private theorem pair48 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(true,1), (true,10), (true,19)] ∧ Clause (colorAt χ) [(false,1), (false,10), (false,19)] :=
  initialPair χ h 48 1 10 19 ⟨2, by rfl⟩
    (by funext i; fin_cases i <;> rfl)
    (by funext i; fin_cases i <;> rfl)
    (by funext i; fin_cases i <;> rfl)

private theorem pair49 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(true,2), (true,11), (true,20)] ∧ Clause (colorAt χ) [(false,2), (false,11), (false,20)] :=
  initialPair χ h 49 2 11 20 ⟨2, by rfl⟩
    (by funext i; fin_cases i <;> rfl)
    (by funext i; fin_cases i <;> rfl)
    (by funext i; fin_cases i <;> rfl)

private theorem pair50 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(true,3), (true,12), (true,21)] ∧ Clause (colorAt χ) [(false,3), (false,12), (false,21)] :=
  initialPair χ h 50 3 12 21 ⟨2, by rfl⟩
    (by funext i; fin_cases i <;> rfl)
    (by funext i; fin_cases i <;> rfl)
    (by funext i; fin_cases i <;> rfl)

private theorem pair51 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(true,1), (true,11), (true,21)] ∧ Clause (colorAt χ) [(false,1), (false,11), (false,21)] :=
  initialPair χ h 51 1 11 21 ⟨0, by rfl⟩
    (by funext i; fin_cases i <;> rfl)
    (by funext i; fin_cases i <;> rfl)
    (by funext i; fin_cases i <;> rfl)

private theorem pair52 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(true,4), (true,13), (true,22)] ∧ Clause (colorAt χ) [(false,4), (false,13), (false,22)] :=
  initialPair χ h 52 4 13 22 ⟨2, by rfl⟩
    (by funext i; fin_cases i <;> rfl)
    (by funext i; fin_cases i <;> rfl)
    (by funext i; fin_cases i <;> rfl)

private theorem pair53 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(true,5), (true,14), (true,23)] ∧ Clause (colorAt χ) [(false,5), (false,14), (false,23)] :=
  initialPair χ h 53 5 14 23 ⟨2, by rfl⟩
    (by funext i; fin_cases i <;> rfl)
    (by funext i; fin_cases i <;> rfl)
    (by funext i; fin_cases i <;> rfl)

private theorem pair54 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(true,6), (true,15), (true,24)] ∧ Clause (colorAt χ) [(false,6), (false,15), (false,24)] :=
  initialPair χ h 54 6 15 24 ⟨2, by rfl⟩
    (by funext i; fin_cases i <;> rfl)
    (by funext i; fin_cases i <;> rfl)
    (by funext i; fin_cases i <;> rfl)

private theorem pair55 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(true,4), (true,14), (true,24)] ∧ Clause (colorAt χ) [(false,4), (false,14), (false,24)] :=
  initialPair χ h 55 4 14 24 ⟨0, by rfl⟩
    (by funext i; fin_cases i <;> rfl)
    (by funext i; fin_cases i <;> rfl)
    (by funext i; fin_cases i <;> rfl)

private theorem pair56 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(true,7), (true,16), (true,25)] ∧ Clause (colorAt χ) [(false,7), (false,16), (false,25)] :=
  initialPair χ h 56 7 16 25 ⟨2, by rfl⟩
    (by funext i; fin_cases i <;> rfl)
    (by funext i; fin_cases i <;> rfl)
    (by funext i; fin_cases i <;> rfl)

private theorem pair57 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(true,8), (true,17), (true,26)] ∧ Clause (colorAt χ) [(false,8), (false,17), (false,26)] :=
  initialPair χ h 57 8 17 26 ⟨2, by rfl⟩
    (by funext i; fin_cases i <;> rfl)
    (by funext i; fin_cases i <;> rfl)
    (by funext i; fin_cases i <;> rfl)

private theorem pair58 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(true,9), (true,18), (true,27)] ∧ Clause (colorAt χ) [(false,9), (false,18), (false,27)] :=
  initialPair χ h 58 9 18 27 ⟨2, by rfl⟩
    (by funext i; fin_cases i <;> rfl)
    (by funext i; fin_cases i <;> rfl)
    (by funext i; fin_cases i <;> rfl)

private theorem pair59 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(true,7), (true,17), (true,27)] ∧ Clause (colorAt χ) [(false,7), (false,17), (false,27)] :=
  initialPair χ h 59 7 17 27 ⟨0, by rfl⟩
    (by funext i; fin_cases i <;> rfl)
    (by funext i; fin_cases i <;> rfl)
    (by funext i; fin_cases i <;> rfl)

private theorem pair60 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(true,1), (true,13), (true,25)] ∧ Clause (colorAt χ) [(false,1), (false,13), (false,25)] :=
  initialPair χ h 60 1 13 25 ⟨1, by rfl⟩
    (by funext i; fin_cases i <;> rfl)
    (by funext i; fin_cases i <;> rfl)
    (by funext i; fin_cases i <;> rfl)

private theorem pair61 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(true,2), (true,14), (true,26)] ∧ Clause (colorAt χ) [(false,2), (false,14), (false,26)] :=
  initialPair χ h 61 2 14 26 ⟨1, by rfl⟩
    (by funext i; fin_cases i <;> rfl)
    (by funext i; fin_cases i <;> rfl)
    (by funext i; fin_cases i <;> rfl)

private theorem pair62 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(true,3), (true,15), (true,27)] ∧ Clause (colorAt χ) [(false,3), (false,15), (false,27)] :=
  initialPair χ h 62 3 15 27 ⟨1, by rfl⟩
    (by funext i; fin_cases i <;> rfl)
    (by funext i; fin_cases i <;> rfl)
    (by funext i; fin_cases i <;> rfl)

private theorem pair63 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(true,1), (true,14), (true,27)] ∧ Clause (colorAt χ) [(false,1), (false,14), (false,27)] :=
  initialPair χ h 63 1 14 27 ⟨0, by rfl⟩
    (by funext i; fin_cases i <;> rfl)
    (by funext i; fin_cases i <;> rfl)
    (by funext i; fin_cases i <;> rfl)

private theorem pair67 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(true,28), (true,29), (true,30)] ∧ Clause (colorAt χ) [(false,28), (false,29), (false,30)] :=
  initialPair χ h 67 28 29 30 ⟨0, by rfl⟩
    (by funext i; fin_cases i <;> rfl)
    (by funext i; fin_cases i <;> rfl)
    (by funext i; fin_cases i <;> rfl)

private theorem pair71 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(true,31), (true,32), (true,33)] ∧ Clause (colorAt χ) [(false,31), (false,32), (false,33)] :=
  initialPair χ h 71 31 32 33 ⟨0, by rfl⟩
    (by funext i; fin_cases i <;> rfl)
    (by funext i; fin_cases i <;> rfl)
    (by funext i; fin_cases i <;> rfl)

private theorem pair75 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(true,34), (true,35), (true,36)] ∧ Clause (colorAt χ) [(false,34), (false,35), (false,36)] :=
  initialPair χ h 75 34 35 36 ⟨0, by rfl⟩
    (by funext i; fin_cases i <;> rfl)
    (by funext i; fin_cases i <;> rfl)
    (by funext i; fin_cases i <;> rfl)

private theorem pair76 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(true,28), (true,31), (true,34)] ∧ Clause (colorAt χ) [(false,28), (false,31), (false,34)] :=
  initialPair χ h 76 28 31 34 ⟨1, by rfl⟩
    (by funext i; fin_cases i <;> rfl)
    (by funext i; fin_cases i <;> rfl)
    (by funext i; fin_cases i <;> rfl)

private theorem pair77 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(true,29), (true,32), (true,35)] ∧ Clause (colorAt χ) [(false,29), (false,32), (false,35)] :=
  initialPair χ h 77 29 32 35 ⟨1, by rfl⟩
    (by funext i; fin_cases i <;> rfl)
    (by funext i; fin_cases i <;> rfl)
    (by funext i; fin_cases i <;> rfl)

private theorem pair78 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(true,30), (true,33), (true,36)] ∧ Clause (colorAt χ) [(false,30), (false,33), (false,36)] :=
  initialPair χ h 78 30 33 36 ⟨1, by rfl⟩
    (by funext i; fin_cases i <;> rfl)
    (by funext i; fin_cases i <;> rfl)
    (by funext i; fin_cases i <;> rfl)

private theorem pair79 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(true,28), (true,32), (true,36)] ∧ Clause (colorAt χ) [(false,28), (false,32), (false,36)] :=
  initialPair χ h 79 28 32 36 ⟨0, by rfl⟩
    (by funext i; fin_cases i <;> rfl)
    (by funext i; fin_cases i <;> rfl)
    (by funext i; fin_cases i <;> rfl)

private theorem pair83 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(true,37), (true,38), (true,39)] ∧ Clause (colorAt χ) [(false,37), (false,38), (false,39)] :=
  initialPair χ h 83 37 38 39 ⟨0, by rfl⟩
    (by funext i; fin_cases i <;> rfl)
    (by funext i; fin_cases i <;> rfl)
    (by funext i; fin_cases i <;> rfl)

private theorem pair87 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(true,40), (true,41), (true,42)] ∧ Clause (colorAt χ) [(false,40), (false,41), (false,42)] :=
  initialPair χ h 87 40 41 42 ⟨0, by rfl⟩
    (by funext i; fin_cases i <;> rfl)
    (by funext i; fin_cases i <;> rfl)
    (by funext i; fin_cases i <;> rfl)

private theorem pair91 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(true,43), (true,44), (true,45)] ∧ Clause (colorAt χ) [(false,43), (false,44), (false,45)] :=
  initialPair χ h 91 43 44 45 ⟨0, by rfl⟩
    (by funext i; fin_cases i <;> rfl)
    (by funext i; fin_cases i <;> rfl)
    (by funext i; fin_cases i <;> rfl)

private theorem pair92 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(true,37), (true,40), (true,43)] ∧ Clause (colorAt χ) [(false,37), (false,40), (false,43)] :=
  initialPair χ h 92 37 40 43 ⟨1, by rfl⟩
    (by funext i; fin_cases i <;> rfl)
    (by funext i; fin_cases i <;> rfl)
    (by funext i; fin_cases i <;> rfl)

private theorem pair93 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(true,38), (true,41), (true,44)] ∧ Clause (colorAt χ) [(false,38), (false,41), (false,44)] :=
  initialPair χ h 93 38 41 44 ⟨1, by rfl⟩
    (by funext i; fin_cases i <;> rfl)
    (by funext i; fin_cases i <;> rfl)
    (by funext i; fin_cases i <;> rfl)

private theorem pair94 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(true,39), (true,42), (true,45)] ∧ Clause (colorAt χ) [(false,39), (false,42), (false,45)] :=
  initialPair χ h 94 39 42 45 ⟨1, by rfl⟩
    (by funext i; fin_cases i <;> rfl)
    (by funext i; fin_cases i <;> rfl)
    (by funext i; fin_cases i <;> rfl)

private theorem pair95 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(true,37), (true,41), (true,45)] ∧ Clause (colorAt χ) [(false,37), (false,41), (false,45)] :=
  initialPair χ h 95 37 41 45 ⟨0, by rfl⟩
    (by funext i; fin_cases i <;> rfl)
    (by funext i; fin_cases i <;> rfl)
    (by funext i; fin_cases i <;> rfl)

private theorem pair99 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(true,46), (true,47), (true,48)] ∧ Clause (colorAt χ) [(false,46), (false,47), (false,48)] :=
  initialPair χ h 99 46 47 48 ⟨0, by rfl⟩
    (by funext i; fin_cases i <;> rfl)
    (by funext i; fin_cases i <;> rfl)
    (by funext i; fin_cases i <;> rfl)

private theorem pair103 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(true,49), (true,50), (true,51)] ∧ Clause (colorAt χ) [(false,49), (false,50), (false,51)] :=
  initialPair χ h 103 49 50 51 ⟨0, by rfl⟩
    (by funext i; fin_cases i <;> rfl)
    (by funext i; fin_cases i <;> rfl)
    (by funext i; fin_cases i <;> rfl)

private theorem pair107 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(true,52), (true,53), (true,54)] ∧ Clause (colorAt χ) [(false,52), (false,53), (false,54)] :=
  initialPair χ h 107 52 53 54 ⟨0, by rfl⟩
    (by funext i; fin_cases i <;> rfl)
    (by funext i; fin_cases i <;> rfl)
    (by funext i; fin_cases i <;> rfl)

private theorem pair109 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(true,47), (true,50), (true,53)] ∧ Clause (colorAt χ) [(false,47), (false,50), (false,53)] :=
  initialPair χ h 109 47 50 53 ⟨1, by rfl⟩
    (by funext i; fin_cases i <;> rfl)
    (by funext i; fin_cases i <;> rfl)
    (by funext i; fin_cases i <;> rfl)

private theorem pair110 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(true,48), (true,51), (true,54)] ∧ Clause (colorAt χ) [(false,48), (false,51), (false,54)] :=
  initialPair χ h 110 48 51 54 ⟨1, by rfl⟩
    (by funext i; fin_cases i <;> rfl)
    (by funext i; fin_cases i <;> rfl)
    (by funext i; fin_cases i <;> rfl)

private theorem pair111 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(true,46), (true,50), (true,54)] ∧ Clause (colorAt χ) [(false,46), (false,50), (false,54)] :=
  initialPair χ h 111 46 50 54 ⟨0, by rfl⟩
    (by funext i; fin_cases i <;> rfl)
    (by funext i; fin_cases i <;> rfl)
    (by funext i; fin_cases i <;> rfl)

private theorem pair112 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(true,28), (true,37), (true,46)] ∧ Clause (colorAt χ) [(false,28), (false,37), (false,46)] :=
  initialPair χ h 112 28 37 46 ⟨2, by rfl⟩
    (by funext i; fin_cases i <;> rfl)
    (by funext i; fin_cases i <;> rfl)
    (by funext i; fin_cases i <;> rfl)

private theorem pair113 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(true,29), (true,38), (true,47)] ∧ Clause (colorAt χ) [(false,29), (false,38), (false,47)] :=
  initialPair χ h 113 29 38 47 ⟨2, by rfl⟩
    (by funext i; fin_cases i <;> rfl)
    (by funext i; fin_cases i <;> rfl)
    (by funext i; fin_cases i <;> rfl)

private theorem pair115 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(true,28), (true,38), (true,48)] ∧ Clause (colorAt χ) [(false,28), (false,38), (false,48)] :=
  initialPair χ h 115 28 38 48 ⟨0, by rfl⟩
    (by funext i; fin_cases i <;> rfl)
    (by funext i; fin_cases i <;> rfl)
    (by funext i; fin_cases i <;> rfl)

private theorem pair116 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(true,31), (true,40), (true,49)] ∧ Clause (colorAt χ) [(false,31), (false,40), (false,49)] :=
  initialPair χ h 116 31 40 49 ⟨2, by rfl⟩
    (by funext i; fin_cases i <;> rfl)
    (by funext i; fin_cases i <;> rfl)
    (by funext i; fin_cases i <;> rfl)

private theorem pair117 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(true,32), (true,41), (true,50)] ∧ Clause (colorAt χ) [(false,32), (false,41), (false,50)] :=
  initialPair χ h 117 32 41 50 ⟨2, by rfl⟩
    (by funext i; fin_cases i <;> rfl)
    (by funext i; fin_cases i <;> rfl)
    (by funext i; fin_cases i <;> rfl)

private theorem pair118 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(true,33), (true,42), (true,51)] ∧ Clause (colorAt χ) [(false,33), (false,42), (false,51)] :=
  initialPair χ h 118 33 42 51 ⟨2, by rfl⟩
    (by funext i; fin_cases i <;> rfl)
    (by funext i; fin_cases i <;> rfl)
    (by funext i; fin_cases i <;> rfl)

private theorem pair119 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(true,31), (true,41), (true,51)] ∧ Clause (colorAt χ) [(false,31), (false,41), (false,51)] :=
  initialPair χ h 119 31 41 51 ⟨0, by rfl⟩
    (by funext i; fin_cases i <;> rfl)
    (by funext i; fin_cases i <;> rfl)
    (by funext i; fin_cases i <;> rfl)

private theorem pair121 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(true,35), (true,44), (true,53)] ∧ Clause (colorAt χ) [(false,35), (false,44), (false,53)] :=
  initialPair χ h 121 35 44 53 ⟨2, by rfl⟩
    (by funext i; fin_cases i <;> rfl)
    (by funext i; fin_cases i <;> rfl)
    (by funext i; fin_cases i <;> rfl)

private theorem pair122 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(true,36), (true,45), (true,54)] ∧ Clause (colorAt χ) [(false,36), (false,45), (false,54)] :=
  initialPair χ h 122 36 45 54 ⟨2, by rfl⟩
    (by funext i; fin_cases i <;> rfl)
    (by funext i; fin_cases i <;> rfl)
    (by funext i; fin_cases i <;> rfl)

private theorem pair123 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(true,34), (true,44), (true,54)] ∧ Clause (colorAt χ) [(false,34), (false,44), (false,54)] :=
  initialPair χ h 123 34 44 54 ⟨0, by rfl⟩
    (by funext i; fin_cases i <;> rfl)
    (by funext i; fin_cases i <;> rfl)
    (by funext i; fin_cases i <;> rfl)

private theorem pair124 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(true,28), (true,40), (true,52)] ∧ Clause (colorAt χ) [(false,28), (false,40), (false,52)] :=
  initialPair χ h 124 28 40 52 ⟨1, by rfl⟩
    (by funext i; fin_cases i <;> rfl)
    (by funext i; fin_cases i <;> rfl)
    (by funext i; fin_cases i <;> rfl)

private theorem pair125 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(true,29), (true,41), (true,53)] ∧ Clause (colorAt χ) [(false,29), (false,41), (false,53)] :=
  initialPair χ h 125 29 41 53 ⟨1, by rfl⟩
    (by funext i; fin_cases i <;> rfl)
    (by funext i; fin_cases i <;> rfl)
    (by funext i; fin_cases i <;> rfl)

private theorem pair126 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(true,30), (true,42), (true,54)] ∧ Clause (colorAt χ) [(false,30), (false,42), (false,54)] :=
  initialPair χ h 126 30 42 54 ⟨1, by rfl⟩
    (by funext i; fin_cases i <;> rfl)
    (by funext i; fin_cases i <;> rfl)
    (by funext i; fin_cases i <;> rfl)

private theorem pair127 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(true,28), (true,41), (true,54)] ∧ Clause (colorAt χ) [(false,28), (false,41), (false,54)] :=
  initialPair χ h 127 28 41 54 ⟨0, by rfl⟩
    (by funext i; fin_cases i <;> rfl)
    (by funext i; fin_cases i <;> rfl)
    (by funext i; fin_cases i <;> rfl)

private theorem pair131 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(true,55), (true,56), (true,57)] ∧ Clause (colorAt χ) [(false,55), (false,56), (false,57)] :=
  initialPair χ h 131 55 56 57 ⟨0, by rfl⟩
    (by funext i; fin_cases i <;> rfl)
    (by funext i; fin_cases i <;> rfl)
    (by funext i; fin_cases i <;> rfl)

private theorem pair135 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(true,58), (true,59), (true,60)] ∧ Clause (colorAt χ) [(false,58), (false,59), (false,60)] :=
  initialPair χ h 135 58 59 60 ⟨0, by rfl⟩
    (by funext i; fin_cases i <;> rfl)
    (by funext i; fin_cases i <;> rfl)
    (by funext i; fin_cases i <;> rfl)

private theorem pair139 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(true,61), (true,62), (true,63)] ∧ Clause (colorAt χ) [(false,61), (false,62), (false,63)] :=
  initialPair χ h 139 61 62 63 ⟨0, by rfl⟩
    (by funext i; fin_cases i <;> rfl)
    (by funext i; fin_cases i <;> rfl)
    (by funext i; fin_cases i <;> rfl)

private theorem pair140 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(true,55), (true,58), (true,61)] ∧ Clause (colorAt χ) [(false,55), (false,58), (false,61)] :=
  initialPair χ h 140 55 58 61 ⟨1, by rfl⟩
    (by funext i; fin_cases i <;> rfl)
    (by funext i; fin_cases i <;> rfl)
    (by funext i; fin_cases i <;> rfl)

private theorem pair141 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(true,56), (true,59), (true,62)] ∧ Clause (colorAt χ) [(false,56), (false,59), (false,62)] :=
  initialPair χ h 141 56 59 62 ⟨1, by rfl⟩
    (by funext i; fin_cases i <;> rfl)
    (by funext i; fin_cases i <;> rfl)
    (by funext i; fin_cases i <;> rfl)

private theorem pair142 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(true,57), (true,60), (true,63)] ∧ Clause (colorAt χ) [(false,57), (false,60), (false,63)] :=
  initialPair χ h 142 57 60 63 ⟨1, by rfl⟩
    (by funext i; fin_cases i <;> rfl)
    (by funext i; fin_cases i <;> rfl)
    (by funext i; fin_cases i <;> rfl)

private theorem pair143 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(true,55), (true,59), (true,63)] ∧ Clause (colorAt χ) [(false,55), (false,59), (false,63)] :=
  initialPair χ h 143 55 59 63 ⟨0, by rfl⟩
    (by funext i; fin_cases i <;> rfl)
    (by funext i; fin_cases i <;> rfl)
    (by funext i; fin_cases i <;> rfl)

private theorem pair147 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(true,64), (true,65), (true,66)] ∧ Clause (colorAt χ) [(false,64), (false,65), (false,66)] :=
  initialPair χ h 147 64 65 66 ⟨0, by rfl⟩
    (by funext i; fin_cases i <;> rfl)
    (by funext i; fin_cases i <;> rfl)
    (by funext i; fin_cases i <;> rfl)

private theorem pair151 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(true,67), (true,68), (true,69)] ∧ Clause (colorAt χ) [(false,67), (false,68), (false,69)] :=
  initialPair χ h 151 67 68 69 ⟨0, by rfl⟩
    (by funext i; fin_cases i <;> rfl)
    (by funext i; fin_cases i <;> rfl)
    (by funext i; fin_cases i <;> rfl)

private theorem pair155 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(true,70), (true,71), (true,72)] ∧ Clause (colorAt χ) [(false,70), (false,71), (false,72)] :=
  initialPair χ h 155 70 71 72 ⟨0, by rfl⟩
    (by funext i; fin_cases i <;> rfl)
    (by funext i; fin_cases i <;> rfl)
    (by funext i; fin_cases i <;> rfl)

private theorem pair156 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(true,64), (true,67), (true,70)] ∧ Clause (colorAt χ) [(false,64), (false,67), (false,70)] :=
  initialPair χ h 156 64 67 70 ⟨1, by rfl⟩
    (by funext i; fin_cases i <;> rfl)
    (by funext i; fin_cases i <;> rfl)
    (by funext i; fin_cases i <;> rfl)

private theorem pair157 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(true,65), (true,68), (true,71)] ∧ Clause (colorAt χ) [(false,65), (false,68), (false,71)] :=
  initialPair χ h 157 65 68 71 ⟨1, by rfl⟩
    (by funext i; fin_cases i <;> rfl)
    (by funext i; fin_cases i <;> rfl)
    (by funext i; fin_cases i <;> rfl)

private theorem pair158 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(true,66), (true,69), (true,72)] ∧ Clause (colorAt χ) [(false,66), (false,69), (false,72)] :=
  initialPair χ h 158 66 69 72 ⟨1, by rfl⟩
    (by funext i; fin_cases i <;> rfl)
    (by funext i; fin_cases i <;> rfl)
    (by funext i; fin_cases i <;> rfl)

private theorem pair159 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(true,64), (true,68), (true,72)] ∧ Clause (colorAt χ) [(false,64), (false,68), (false,72)] :=
  initialPair χ h 159 64 68 72 ⟨0, by rfl⟩
    (by funext i; fin_cases i <;> rfl)
    (by funext i; fin_cases i <;> rfl)
    (by funext i; fin_cases i <;> rfl)

private theorem pair163 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(true,73), (true,74), (true,75)] ∧ Clause (colorAt χ) [(false,73), (false,74), (false,75)] :=
  initialPair χ h 163 73 74 75 ⟨0, by rfl⟩
    (by funext i; fin_cases i <;> rfl)
    (by funext i; fin_cases i <;> rfl)
    (by funext i; fin_cases i <;> rfl)

private theorem pair167 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(true,76), (true,77), (true,78)] ∧ Clause (colorAt χ) [(false,76), (false,77), (false,78)] :=
  initialPair χ h 167 76 77 78 ⟨0, by rfl⟩
    (by funext i; fin_cases i <;> rfl)
    (by funext i; fin_cases i <;> rfl)
    (by funext i; fin_cases i <;> rfl)

private theorem pair171 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(true,79), (true,80), (true,81)] ∧ Clause (colorAt χ) [(false,79), (false,80), (false,81)] :=
  initialPair χ h 171 79 80 81 ⟨0, by rfl⟩
    (by funext i; fin_cases i <;> rfl)
    (by funext i; fin_cases i <;> rfl)
    (by funext i; fin_cases i <;> rfl)

private theorem pair172 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(true,73), (true,76), (true,79)] ∧ Clause (colorAt χ) [(false,73), (false,76), (false,79)] :=
  initialPair χ h 172 73 76 79 ⟨1, by rfl⟩
    (by funext i; fin_cases i <;> rfl)
    (by funext i; fin_cases i <;> rfl)
    (by funext i; fin_cases i <;> rfl)

private theorem pair173 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(true,74), (true,77), (true,80)] ∧ Clause (colorAt χ) [(false,74), (false,77), (false,80)] :=
  initialPair χ h 173 74 77 80 ⟨1, by rfl⟩
    (by funext i; fin_cases i <;> rfl)
    (by funext i; fin_cases i <;> rfl)
    (by funext i; fin_cases i <;> rfl)

private theorem pair174 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(true,75), (true,78), (true,81)] ∧ Clause (colorAt χ) [(false,75), (false,78), (false,81)] :=
  initialPair χ h 174 75 78 81 ⟨1, by rfl⟩
    (by funext i; fin_cases i <;> rfl)
    (by funext i; fin_cases i <;> rfl)
    (by funext i; fin_cases i <;> rfl)

private theorem pair175 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(true,73), (true,77), (true,81)] ∧ Clause (colorAt χ) [(false,73), (false,77), (false,81)] :=
  initialPair χ h 175 73 77 81 ⟨0, by rfl⟩
    (by funext i; fin_cases i <;> rfl)
    (by funext i; fin_cases i <;> rfl)
    (by funext i; fin_cases i <;> rfl)

private theorem pair176 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(true,55), (true,64), (true,73)] ∧ Clause (colorAt χ) [(false,55), (false,64), (false,73)] :=
  initialPair χ h 176 55 64 73 ⟨2, by rfl⟩
    (by funext i; fin_cases i <;> rfl)
    (by funext i; fin_cases i <;> rfl)
    (by funext i; fin_cases i <;> rfl)

private theorem pair178 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(true,57), (true,66), (true,75)] ∧ Clause (colorAt χ) [(false,57), (false,66), (false,75)] :=
  initialPair χ h 178 57 66 75 ⟨2, by rfl⟩
    (by funext i; fin_cases i <;> rfl)
    (by funext i; fin_cases i <;> rfl)
    (by funext i; fin_cases i <;> rfl)

private theorem pair179 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(true,55), (true,65), (true,75)] ∧ Clause (colorAt χ) [(false,55), (false,65), (false,75)] :=
  initialPair χ h 179 55 65 75 ⟨0, by rfl⟩
    (by funext i; fin_cases i <;> rfl)
    (by funext i; fin_cases i <;> rfl)
    (by funext i; fin_cases i <;> rfl)

private theorem pair180 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(true,58), (true,67), (true,76)] ∧ Clause (colorAt χ) [(false,58), (false,67), (false,76)] :=
  initialPair χ h 180 58 67 76 ⟨2, by rfl⟩
    (by funext i; fin_cases i <;> rfl)
    (by funext i; fin_cases i <;> rfl)
    (by funext i; fin_cases i <;> rfl)

private theorem pair181 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(true,59), (true,68), (true,77)] ∧ Clause (colorAt χ) [(false,59), (false,68), (false,77)] :=
  initialPair χ h 181 59 68 77 ⟨2, by rfl⟩
    (by funext i; fin_cases i <;> rfl)
    (by funext i; fin_cases i <;> rfl)
    (by funext i; fin_cases i <;> rfl)

private theorem pair182 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(true,60), (true,69), (true,78)] ∧ Clause (colorAt χ) [(false,60), (false,69), (false,78)] :=
  initialPair χ h 182 60 69 78 ⟨2, by rfl⟩
    (by funext i; fin_cases i <;> rfl)
    (by funext i; fin_cases i <;> rfl)
    (by funext i; fin_cases i <;> rfl)

private theorem pair183 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(true,58), (true,68), (true,78)] ∧ Clause (colorAt χ) [(false,58), (false,68), (false,78)] :=
  initialPair χ h 183 58 68 78 ⟨0, by rfl⟩
    (by funext i; fin_cases i <;> rfl)
    (by funext i; fin_cases i <;> rfl)
    (by funext i; fin_cases i <;> rfl)

private theorem pair184 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(true,61), (true,70), (true,79)] ∧ Clause (colorAt χ) [(false,61), (false,70), (false,79)] :=
  initialPair χ h 184 61 70 79 ⟨2, by rfl⟩
    (by funext i; fin_cases i <;> rfl)
    (by funext i; fin_cases i <;> rfl)
    (by funext i; fin_cases i <;> rfl)

private theorem pair185 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(true,62), (true,71), (true,80)] ∧ Clause (colorAt χ) [(false,62), (false,71), (false,80)] :=
  initialPair χ h 185 62 71 80 ⟨2, by rfl⟩
    (by funext i; fin_cases i <;> rfl)
    (by funext i; fin_cases i <;> rfl)
    (by funext i; fin_cases i <;> rfl)

private theorem pair186 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(true,63), (true,72), (true,81)] ∧ Clause (colorAt χ) [(false,63), (false,72), (false,81)] :=
  initialPair χ h 186 63 72 81 ⟨2, by rfl⟩
    (by funext i; fin_cases i <;> rfl)
    (by funext i; fin_cases i <;> rfl)
    (by funext i; fin_cases i <;> rfl)

private theorem pair187 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(true,61), (true,71), (true,81)] ∧ Clause (colorAt χ) [(false,61), (false,71), (false,81)] :=
  initialPair χ h 187 61 71 81 ⟨0, by rfl⟩
    (by funext i; fin_cases i <;> rfl)
    (by funext i; fin_cases i <;> rfl)
    (by funext i; fin_cases i <;> rfl)

private theorem pair188 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(true,55), (true,67), (true,79)] ∧ Clause (colorAt χ) [(false,55), (false,67), (false,79)] :=
  initialPair χ h 188 55 67 79 ⟨1, by rfl⟩
    (by funext i; fin_cases i <;> rfl)
    (by funext i; fin_cases i <;> rfl)
    (by funext i; fin_cases i <;> rfl)

private theorem pair189 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(true,56), (true,68), (true,80)] ∧ Clause (colorAt χ) [(false,56), (false,68), (false,80)] :=
  initialPair χ h 189 56 68 80 ⟨1, by rfl⟩
    (by funext i; fin_cases i <;> rfl)
    (by funext i; fin_cases i <;> rfl)
    (by funext i; fin_cases i <;> rfl)

private theorem pair190 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(true,57), (true,69), (true,81)] ∧ Clause (colorAt χ) [(false,57), (false,69), (false,81)] :=
  initialPair χ h 190 57 69 81 ⟨1, by rfl⟩
    (by funext i; fin_cases i <;> rfl)
    (by funext i; fin_cases i <;> rfl)
    (by funext i; fin_cases i <;> rfl)

private theorem pair191 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(true,55), (true,68), (true,81)] ∧ Clause (colorAt χ) [(false,55), (false,68), (false,81)] :=
  initialPair χ h 191 55 68 81 ⟨0, by rfl⟩
    (by funext i; fin_cases i <;> rfl)
    (by funext i; fin_cases i <;> rfl)
    (by funext i; fin_cases i <;> rfl)

private theorem pair192 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(true,1), (true,28), (true,55)] ∧ Clause (colorAt χ) [(false,1), (false,28), (false,55)] :=
  initialPair χ h 192 1 28 55 ⟨3, by rfl⟩
    (by funext i; fin_cases i <;> rfl)
    (by funext i; fin_cases i <;> rfl)
    (by funext i; fin_cases i <;> rfl)

private theorem pair193 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(true,2), (true,29), (true,56)] ∧ Clause (colorAt χ) [(false,2), (false,29), (false,56)] :=
  initialPair χ h 193 2 29 56 ⟨3, by rfl⟩
    (by funext i; fin_cases i <;> rfl)
    (by funext i; fin_cases i <;> rfl)
    (by funext i; fin_cases i <;> rfl)

private theorem pair194 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(true,3), (true,30), (true,57)] ∧ Clause (colorAt χ) [(false,3), (false,30), (false,57)] :=
  initialPair χ h 194 3 30 57 ⟨3, by rfl⟩
    (by funext i; fin_cases i <;> rfl)
    (by funext i; fin_cases i <;> rfl)
    (by funext i; fin_cases i <;> rfl)

private theorem pair195 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(true,1), (true,29), (true,57)] ∧ Clause (colorAt χ) [(false,1), (false,29), (false,57)] :=
  initialPair χ h 195 1 29 57 ⟨0, by rfl⟩
    (by funext i; fin_cases i <;> rfl)
    (by funext i; fin_cases i <;> rfl)
    (by funext i; fin_cases i <;> rfl)

private theorem pair196 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(true,4), (true,31), (true,58)] ∧ Clause (colorAt χ) [(false,4), (false,31), (false,58)] :=
  initialPair χ h 196 4 31 58 ⟨3, by rfl⟩
    (by funext i; fin_cases i <;> rfl)
    (by funext i; fin_cases i <;> rfl)
    (by funext i; fin_cases i <;> rfl)

private theorem pair197 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(true,5), (true,32), (true,59)] ∧ Clause (colorAt χ) [(false,5), (false,32), (false,59)] :=
  initialPair χ h 197 5 32 59 ⟨3, by rfl⟩
    (by funext i; fin_cases i <;> rfl)
    (by funext i; fin_cases i <;> rfl)
    (by funext i; fin_cases i <;> rfl)

private theorem pair198 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(true,6), (true,33), (true,60)] ∧ Clause (colorAt χ) [(false,6), (false,33), (false,60)] :=
  initialPair χ h 198 6 33 60 ⟨3, by rfl⟩
    (by funext i; fin_cases i <;> rfl)
    (by funext i; fin_cases i <;> rfl)
    (by funext i; fin_cases i <;> rfl)

private theorem pair199 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(true,4), (true,32), (true,60)] ∧ Clause (colorAt χ) [(false,4), (false,32), (false,60)] :=
  initialPair χ h 199 4 32 60 ⟨0, by rfl⟩
    (by funext i; fin_cases i <;> rfl)
    (by funext i; fin_cases i <;> rfl)
    (by funext i; fin_cases i <;> rfl)

private theorem pair201 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(true,8), (true,35), (true,62)] ∧ Clause (colorAt χ) [(false,8), (false,35), (false,62)] :=
  initialPair χ h 201 8 35 62 ⟨3, by rfl⟩
    (by funext i; fin_cases i <;> rfl)
    (by funext i; fin_cases i <;> rfl)
    (by funext i; fin_cases i <;> rfl)

private theorem pair202 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(true,9), (true,36), (true,63)] ∧ Clause (colorAt χ) [(false,9), (false,36), (false,63)] :=
  initialPair χ h 202 9 36 63 ⟨3, by rfl⟩
    (by funext i; fin_cases i <;> rfl)
    (by funext i; fin_cases i <;> rfl)
    (by funext i; fin_cases i <;> rfl)

private theorem pair203 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(true,7), (true,35), (true,63)] ∧ Clause (colorAt χ) [(false,7), (false,35), (false,63)] :=
  initialPair χ h 203 7 35 63 ⟨0, by rfl⟩
    (by funext i; fin_cases i <;> rfl)
    (by funext i; fin_cases i <;> rfl)
    (by funext i; fin_cases i <;> rfl)

private theorem pair204 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(true,1), (true,31), (true,61)] ∧ Clause (colorAt χ) [(false,1), (false,31), (false,61)] :=
  initialPair χ h 204 1 31 61 ⟨1, by rfl⟩
    (by funext i; fin_cases i <;> rfl)
    (by funext i; fin_cases i <;> rfl)
    (by funext i; fin_cases i <;> rfl)

private theorem pair205 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(true,2), (true,32), (true,62)] ∧ Clause (colorAt χ) [(false,2), (false,32), (false,62)] :=
  initialPair χ h 205 2 32 62 ⟨1, by rfl⟩
    (by funext i; fin_cases i <;> rfl)
    (by funext i; fin_cases i <;> rfl)
    (by funext i; fin_cases i <;> rfl)

private theorem pair206 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(true,3), (true,33), (true,63)] ∧ Clause (colorAt χ) [(false,3), (false,33), (false,63)] :=
  initialPair χ h 206 3 33 63 ⟨1, by rfl⟩
    (by funext i; fin_cases i <;> rfl)
    (by funext i; fin_cases i <;> rfl)
    (by funext i; fin_cases i <;> rfl)

private theorem pair207 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(true,1), (true,32), (true,63)] ∧ Clause (colorAt χ) [(false,1), (false,32), (false,63)] :=
  initialPair χ h 207 1 32 63 ⟨0, by rfl⟩
    (by funext i; fin_cases i <;> rfl)
    (by funext i; fin_cases i <;> rfl)
    (by funext i; fin_cases i <;> rfl)

private theorem pair208 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(true,10), (true,37), (true,64)] ∧ Clause (colorAt χ) [(false,10), (false,37), (false,64)] :=
  initialPair χ h 208 10 37 64 ⟨3, by rfl⟩
    (by funext i; fin_cases i <;> rfl)
    (by funext i; fin_cases i <;> rfl)
    (by funext i; fin_cases i <;> rfl)

private theorem pair209 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(true,11), (true,38), (true,65)] ∧ Clause (colorAt χ) [(false,11), (false,38), (false,65)] :=
  initialPair χ h 209 11 38 65 ⟨3, by rfl⟩
    (by funext i; fin_cases i <;> rfl)
    (by funext i; fin_cases i <;> rfl)
    (by funext i; fin_cases i <;> rfl)

private theorem pair210 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(true,12), (true,39), (true,66)] ∧ Clause (colorAt χ) [(false,12), (false,39), (false,66)] :=
  initialPair χ h 210 12 39 66 ⟨3, by rfl⟩
    (by funext i; fin_cases i <;> rfl)
    (by funext i; fin_cases i <;> rfl)
    (by funext i; fin_cases i <;> rfl)

private theorem pair211 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(true,10), (true,38), (true,66)] ∧ Clause (colorAt χ) [(false,10), (false,38), (false,66)] :=
  initialPair χ h 211 10 38 66 ⟨0, by rfl⟩
    (by funext i; fin_cases i <;> rfl)
    (by funext i; fin_cases i <;> rfl)
    (by funext i; fin_cases i <;> rfl)

private theorem pair212 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(true,13), (true,40), (true,67)] ∧ Clause (colorAt χ) [(false,13), (false,40), (false,67)] :=
  initialPair χ h 212 13 40 67 ⟨3, by rfl⟩
    (by funext i; fin_cases i <;> rfl)
    (by funext i; fin_cases i <;> rfl)
    (by funext i; fin_cases i <;> rfl)

private theorem pair213 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(true,14), (true,41), (true,68)] ∧ Clause (colorAt χ) [(false,14), (false,41), (false,68)] :=
  initialPair χ h 213 14 41 68 ⟨3, by rfl⟩
    (by funext i; fin_cases i <;> rfl)
    (by funext i; fin_cases i <;> rfl)
    (by funext i; fin_cases i <;> rfl)

private theorem pair214 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(true,15), (true,42), (true,69)] ∧ Clause (colorAt χ) [(false,15), (false,42), (false,69)] :=
  initialPair χ h 214 15 42 69 ⟨3, by rfl⟩
    (by funext i; fin_cases i <;> rfl)
    (by funext i; fin_cases i <;> rfl)
    (by funext i; fin_cases i <;> rfl)

private theorem pair215 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(true,13), (true,41), (true,69)] ∧ Clause (colorAt χ) [(false,13), (false,41), (false,69)] :=
  initialPair χ h 215 13 41 69 ⟨0, by rfl⟩
    (by funext i; fin_cases i <;> rfl)
    (by funext i; fin_cases i <;> rfl)
    (by funext i; fin_cases i <;> rfl)

private theorem pair216 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(true,16), (true,43), (true,70)] ∧ Clause (colorAt χ) [(false,16), (false,43), (false,70)] :=
  initialPair χ h 216 16 43 70 ⟨3, by rfl⟩
    (by funext i; fin_cases i <;> rfl)
    (by funext i; fin_cases i <;> rfl)
    (by funext i; fin_cases i <;> rfl)

private theorem pair218 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(true,18), (true,45), (true,72)] ∧ Clause (colorAt χ) [(false,18), (false,45), (false,72)] :=
  initialPair χ h 218 18 45 72 ⟨3, by rfl⟩
    (by funext i; fin_cases i <;> rfl)
    (by funext i; fin_cases i <;> rfl)
    (by funext i; fin_cases i <;> rfl)

private theorem pair219 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(true,16), (true,44), (true,72)] ∧ Clause (colorAt χ) [(false,16), (false,44), (false,72)] :=
  initialPair χ h 219 16 44 72 ⟨0, by rfl⟩
    (by funext i; fin_cases i <;> rfl)
    (by funext i; fin_cases i <;> rfl)
    (by funext i; fin_cases i <;> rfl)

private theorem pair220 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(true,10), (true,40), (true,70)] ∧ Clause (colorAt χ) [(false,10), (false,40), (false,70)] :=
  initialPair χ h 220 10 40 70 ⟨1, by rfl⟩
    (by funext i; fin_cases i <;> rfl)
    (by funext i; fin_cases i <;> rfl)
    (by funext i; fin_cases i <;> rfl)

private theorem pair221 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(true,11), (true,41), (true,71)] ∧ Clause (colorAt χ) [(false,11), (false,41), (false,71)] :=
  initialPair χ h 221 11 41 71 ⟨1, by rfl⟩
    (by funext i; fin_cases i <;> rfl)
    (by funext i; fin_cases i <;> rfl)
    (by funext i; fin_cases i <;> rfl)

private theorem pair222 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(true,12), (true,42), (true,72)] ∧ Clause (colorAt χ) [(false,12), (false,42), (false,72)] :=
  initialPair χ h 222 12 42 72 ⟨1, by rfl⟩
    (by funext i; fin_cases i <;> rfl)
    (by funext i; fin_cases i <;> rfl)
    (by funext i; fin_cases i <;> rfl)

private theorem pair223 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(true,10), (true,41), (true,72)] ∧ Clause (colorAt χ) [(false,10), (false,41), (false,72)] :=
  initialPair χ h 223 10 41 72 ⟨0, by rfl⟩
    (by funext i; fin_cases i <;> rfl)
    (by funext i; fin_cases i <;> rfl)
    (by funext i; fin_cases i <;> rfl)

private theorem pair224 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(true,19), (true,46), (true,73)] ∧ Clause (colorAt χ) [(false,19), (false,46), (false,73)] :=
  initialPair χ h 224 19 46 73 ⟨3, by rfl⟩
    (by funext i; fin_cases i <;> rfl)
    (by funext i; fin_cases i <;> rfl)
    (by funext i; fin_cases i <;> rfl)

private theorem pair229 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(true,23), (true,50), (true,77)] ∧ Clause (colorAt χ) [(false,23), (false,50), (false,77)] :=
  initialPair χ h 229 23 50 77 ⟨3, by rfl⟩
    (by funext i; fin_cases i <;> rfl)
    (by funext i; fin_cases i <;> rfl)
    (by funext i; fin_cases i <;> rfl)

private theorem pair231 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(true,22), (true,50), (true,78)] ∧ Clause (colorAt χ) [(false,22), (false,50), (false,78)] :=
  initialPair χ h 231 22 50 78 ⟨0, by rfl⟩
    (by funext i; fin_cases i <;> rfl)
    (by funext i; fin_cases i <;> rfl)
    (by funext i; fin_cases i <;> rfl)

private theorem pair233 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(true,26), (true,53), (true,80)] ∧ Clause (colorAt χ) [(false,26), (false,53), (false,80)] :=
  initialPair χ h 233 26 53 80 ⟨3, by rfl⟩
    (by funext i; fin_cases i <;> rfl)
    (by funext i; fin_cases i <;> rfl)
    (by funext i; fin_cases i <;> rfl)

private theorem pair234 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(true,27), (true,54), (true,81)] ∧ Clause (colorAt χ) [(false,27), (false,54), (false,81)] :=
  initialPair χ h 234 27 54 81 ⟨3, by rfl⟩
    (by funext i; fin_cases i <;> rfl)
    (by funext i; fin_cases i <;> rfl)
    (by funext i; fin_cases i <;> rfl)

private theorem pair235 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(true,25), (true,53), (true,81)] ∧ Clause (colorAt χ) [(false,25), (false,53), (false,81)] :=
  initialPair χ h 235 25 53 81 ⟨0, by rfl⟩
    (by funext i; fin_cases i <;> rfl)
    (by funext i; fin_cases i <;> rfl)
    (by funext i; fin_cases i <;> rfl)

private theorem pair237 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(true,20), (true,50), (true,80)] ∧ Clause (colorAt χ) [(false,20), (false,50), (false,80)] :=
  initialPair χ h 237 20 50 80 ⟨1, by rfl⟩
    (by funext i; fin_cases i <;> rfl)
    (by funext i; fin_cases i <;> rfl)
    (by funext i; fin_cases i <;> rfl)

private theorem pair239 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(true,19), (true,50), (true,81)] ∧ Clause (colorAt χ) [(false,19), (false,50), (false,81)] :=
  initialPair χ h 239 19 50 81 ⟨0, by rfl⟩
    (by funext i; fin_cases i <;> rfl)
    (by funext i; fin_cases i <;> rfl)
    (by funext i; fin_cases i <;> rfl)

private theorem pair240 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(true,1), (true,37), (true,73)] ∧ Clause (colorAt χ) [(false,1), (false,37), (false,73)] :=
  initialPair χ h 240 1 37 73 ⟨2, by rfl⟩
    (by funext i; fin_cases i <;> rfl)
    (by funext i; fin_cases i <;> rfl)
    (by funext i; fin_cases i <;> rfl)

private theorem pair241 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(true,2), (true,38), (true,74)] ∧ Clause (colorAt χ) [(false,2), (false,38), (false,74)] :=
  initialPair χ h 241 2 38 74 ⟨2, by rfl⟩
    (by funext i; fin_cases i <;> rfl)
    (by funext i; fin_cases i <;> rfl)
    (by funext i; fin_cases i <;> rfl)

private theorem pair242 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(true,3), (true,39), (true,75)] ∧ Clause (colorAt χ) [(false,3), (false,39), (false,75)] :=
  initialPair χ h 242 3 39 75 ⟨2, by rfl⟩
    (by funext i; fin_cases i <;> rfl)
    (by funext i; fin_cases i <;> rfl)
    (by funext i; fin_cases i <;> rfl)

private theorem pair243 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(true,1), (true,38), (true,75)] ∧ Clause (colorAt χ) [(false,1), (false,38), (false,75)] :=
  initialPair χ h 243 1 38 75 ⟨0, by rfl⟩
    (by funext i; fin_cases i <;> rfl)
    (by funext i; fin_cases i <;> rfl)
    (by funext i; fin_cases i <;> rfl)

private theorem pair244 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(true,4), (true,40), (true,76)] ∧ Clause (colorAt χ) [(false,4), (false,40), (false,76)] :=
  initialPair χ h 244 4 40 76 ⟨2, by rfl⟩
    (by funext i; fin_cases i <;> rfl)
    (by funext i; fin_cases i <;> rfl)
    (by funext i; fin_cases i <;> rfl)

private theorem pair245 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(true,5), (true,41), (true,77)] ∧ Clause (colorAt χ) [(false,5), (false,41), (false,77)] :=
  initialPair χ h 245 5 41 77 ⟨2, by rfl⟩
    (by funext i; fin_cases i <;> rfl)
    (by funext i; fin_cases i <;> rfl)
    (by funext i; fin_cases i <;> rfl)

private theorem pair247 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(true,4), (true,41), (true,78)] ∧ Clause (colorAt χ) [(false,4), (false,41), (false,78)] :=
  initialPair χ h 247 4 41 78 ⟨0, by rfl⟩
    (by funext i; fin_cases i <;> rfl)
    (by funext i; fin_cases i <;> rfl)
    (by funext i; fin_cases i <;> rfl)

private theorem pair248 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(true,7), (true,43), (true,79)] ∧ Clause (colorAt χ) [(false,7), (false,43), (false,79)] :=
  initialPair χ h 248 7 43 79 ⟨2, by rfl⟩
    (by funext i; fin_cases i <;> rfl)
    (by funext i; fin_cases i <;> rfl)
    (by funext i; fin_cases i <;> rfl)

private theorem pair249 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(true,8), (true,44), (true,80)] ∧ Clause (colorAt χ) [(false,8), (false,44), (false,80)] :=
  initialPair χ h 249 8 44 80 ⟨2, by rfl⟩
    (by funext i; fin_cases i <;> rfl)
    (by funext i; fin_cases i <;> rfl)
    (by funext i; fin_cases i <;> rfl)

private theorem pair250 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(true,9), (true,45), (true,81)] ∧ Clause (colorAt χ) [(false,9), (false,45), (false,81)] :=
  initialPair χ h 250 9 45 81 ⟨2, by rfl⟩
    (by funext i; fin_cases i <;> rfl)
    (by funext i; fin_cases i <;> rfl)
    (by funext i; fin_cases i <;> rfl)

private theorem pair251 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(true,7), (true,44), (true,81)] ∧ Clause (colorAt χ) [(false,7), (false,44), (false,81)] :=
  initialPair χ h 251 7 44 81 ⟨0, by rfl⟩
    (by funext i; fin_cases i <;> rfl)
    (by funext i; fin_cases i <;> rfl)
    (by funext i; fin_cases i <;> rfl)

private theorem pair252 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(true,1), (true,40), (true,79)] ∧ Clause (colorAt χ) [(false,1), (false,40), (false,79)] :=
  initialPair χ h 252 1 40 79 ⟨1, by rfl⟩
    (by funext i; fin_cases i <;> rfl)
    (by funext i; fin_cases i <;> rfl)
    (by funext i; fin_cases i <;> rfl)

private theorem pair253 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(true,2), (true,41), (true,80)] ∧ Clause (colorAt χ) [(false,2), (false,41), (false,80)] :=
  initialPair χ h 253 2 41 80 ⟨1, by rfl⟩
    (by funext i; fin_cases i <;> rfl)
    (by funext i; fin_cases i <;> rfl)
    (by funext i; fin_cases i <;> rfl)

private theorem pair254 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(true,3), (true,42), (true,81)] ∧ Clause (colorAt χ) [(false,3), (false,42), (false,81)] :=
  initialPair χ h 254 3 42 81 ⟨1, by rfl⟩
    (by funext i; fin_cases i <;> rfl)
    (by funext i; fin_cases i <;> rfl)
    (by funext i; fin_cases i <;> rfl)

private theorem pair255 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(true,1), (true,41), (true,81)] ∧ Clause (colorAt χ) [(false,1), (false,41), (false,81)] :=
  initialPair χ h 255 1 41 81 ⟨0, by rfl⟩
    (by funext i; fin_cases i <;> rfl)
    (by funext i; fin_cases i <;> rfl)
    (by funext i; fin_cases i <;> rfl)

private theorem step350 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,81), (false,77), (true,76), (true,79)] :=
  resolution 73 (pair172 χ h).1 (pair175 χ h).2 (by rfl)

private theorem step351 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,81), (false,78), (false,77), (true,79)] :=
  resolution 76 (step350 χ h) (pair167 χ h).2 (by rfl)

private theorem step352 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,81), (false,78), (true,59), (true,68), (true,79)] :=
  resolution 77 (pair181 χ h).1 (step351 χ h) (by rfl)

private theorem step353 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,81), (false,78), (false,55), (true,59), (true,79)] :=
  resolution 68 (step352 χ h) (pair191 χ h).2 (by rfl)

private theorem step354 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,81), (false,78), (true,59), (true,63), (true,79)] :=
  resolution 55 (pair143 χ h).1 (step353 χ h) (by rfl)

private theorem step355 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,81), (false,78), (false,32), (false,5), (true,63), (true,79)] :=
  resolution 59 (step354 χ h) (pair197 χ h).2 (by rfl)

private theorem step359 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,8), (false,7), (true,1), (true,5)] :=
  resolution 9 (pair15 χ h).1 (pair11 χ h).2 (by rfl)

private theorem step360 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,7), (true,1), (true,2), (true,5)] :=
  resolution 8 (pair13 χ h).1 (step359 χ h) (by rfl)

private theorem step361 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,81), (false,78), (false,32), (false,5), (true,68), (true,79)] :=
  resolution 59 (step352 χ h) (pair197 χ h).2 (by rfl)

private theorem step362 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,81), (false,78), (false,32), (false,7), (true,1), (true,2), (true,68), (true,79)] :=
  resolution 5 (step360 χ h) (step361 χ h) (by rfl)

private theorem step363 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,81), (false,78), (false,55), (false,32), (false,7), (true,1), (true,2), (true,79)] :=
  resolution 68 (step362 χ h) (pair191 χ h).2 (by rfl)

private theorem step364 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,81), (false,78), (false,32), (false,7), (true,1), (true,2), (true,28), (true,79)] :=
  resolution 55 (pair192 χ h).1 (step363 χ h) (by rfl)

private theorem step365 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,81), (false,78), (false,32), (true,2), (true,8), (true,63), (true,79)] :=
  resolution 5 (pair13 χ h).1 (step355 χ h) (by rfl)

private theorem step366 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,81), (false,78), (false,32), (false,9), (false,7), (true,2), (true,63), (true,79)] :=
  resolution 8 (step365 χ h) (pair11 χ h).2 (by rfl)

private theorem step367 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,81), (false,78), (false,32), (false,7), (true,2), (true,36), (true,63), (true,79)] :=
  resolution 9 (pair202 χ h).1 (step366 χ h) (by rfl)

private theorem step368 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,81), (false,78), (false,32), (false,28), (false,7), (true,2), (true,63), (true,79)] :=
  resolution 36 (step367 χ h) (pair79 χ h).2 (by rfl)

private theorem step369 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,81), (false,78), (false,32), (false,7), (true,1), (true,2), (true,63), (true,79)] :=
  resolution 28 (step364 χ h) (step368 χ h) (by rfl)

private theorem step370 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,81), (false,78), (false,7), (true,1), (true,2), (true,63), (true,79)] :=
  resolution 32 (pair207 χ h).1 (step369 χ h) (by rfl)

private theorem step371 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,81), (false,78), (false,72), (false,7), (true,1), (true,2), (true,79)] :=
  resolution 63 (step370 χ h) (pair186 χ h).2 (by rfl)

private theorem step372 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,81), (false,78), (false,7), (true,1), (true,2), (true,10), (true,41), (true,79)] :=
  resolution 72 (pair223 χ h).1 (step371 χ h) (by rfl)

private theorem step373 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,22), (false,19), (true,1), (true,13)] :=
  resolution 25 (pair60 χ h).1 (pair44 χ h).2 (by rfl)

private theorem step374 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,22), (true,1), (true,13), (true,23), (true,27)] :=
  resolution 19 (pair47 χ h).1 (step373 χ h) (by rfl)

private theorem step375 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,22), (false,14), (false,5), (true,1), (true,13), (true,27)] :=
  resolution 23 (step374 χ h) (pair53 χ h).2 (by rfl)

private theorem step376 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,22), (false,14), (true,1), (true,2), (true,8), (true,13), (true,27)] :=
  resolution 5 (pair13 χ h).1 (step375 χ h) (by rfl)

private theorem step377 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,22), (false,14), (false,9), (false,7), (true,1), (true,2), (true,13), (true,27)] :=
  resolution 8 (step376 χ h) (pair11 χ h).2 (by rfl)

private theorem step378 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,22), (false,14), (false,7), (true,1), (true,2), (true,13), (true,18), (true,27)] :=
  resolution 9 (pair58 χ h).1 (step377 χ h) (by rfl)

private theorem step379 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,14), (false,7), (true,1), (true,2), (true,4), (true,13), (true,18), (true,27)] :=
  resolution 22 (pair52 χ h).1 (step378 χ h) (by rfl)

private theorem step380 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,14), (false,10), (false,7), (true,1), (true,2), (true,4), (true,13), (true,27)] :=
  resolution 18 (step379 χ h) (pair31 χ h).2 (by rfl)

private theorem step381 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,15), (false,14), (false,10), (false,7), (true,1), (true,2), (true,4), (true,27)] :=
  resolution 13 (step380 χ h) (pair23 χ h).2 (by rfl)

private theorem step382 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,15), (false,10), (false,7), (true,1), (true,2), (true,4), (true,27)] :=
  resolution 14 (pair63 χ h).1 (step381 χ h) (by rfl)

private theorem step383 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,15), (false,10), (false,7), (false,3), (true,1), (true,2), (true,4)] :=
  resolution 27 (step382 χ h) (pair62 χ h).2 (by rfl)

private theorem step384 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,10), (false,7), (false,3), (true,1), (true,2), (true,4), (true,42), (true,69)] :=
  resolution 15 (pair214 χ h).1 (step383 χ h) (by rfl)

private theorem step385 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,81), (false,57), (false,10), (false,7), (false,3), (true,1), (true,2), (true,4), (true,42)] :=
  resolution 69 (step384 χ h) (pair190 χ h).2 (by rfl)

private theorem step386 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,81), (false,10), (false,7), (false,3), (true,1), (true,2), (true,4), (true,42), (true,66), (true,75)] :=
  resolution 57 (pair178 χ h).1 (step385 χ h) (by rfl)

private theorem step387 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,81), (false,38), (false,10), (false,7), (false,3), (true,1), (true,2), (true,4), (true,42), (true,75)] :=
  resolution 66 (step386 χ h) (pair211 χ h).2 (by rfl)

private theorem step388 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,81), (false,78), (false,38), (false,7), (false,3), (true,1), (true,2), (true,4), (true,41), (true,42), (true,75), (true,79)] :=
  resolution 10 (step372 χ h) (step387 χ h) (by rfl)

private theorem step389 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,81), (false,78), (false,7), (false,3), (true,1), (true,2), (true,4), (true,41), (true,42), (true,75), (true,79)] :=
  resolution 38 (pair243 χ h).1 (step388 χ h) (by rfl)

private theorem step390 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,81), (false,78), (false,7), (false,3), (true,1), (true,2), (true,4), (true,41), (true,42), (true,79)] :=
  resolution 75 (step389 χ h) (pair174 χ h).2 (by rfl)

private theorem step391 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,81), (false,7), (false,3), (true,1), (true,2), (true,4), (true,41), (true,42), (true,79)] :=
  resolution 78 (pair247 χ h).1 (step390 χ h) (by rfl)

private theorem step392 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,81), (false,3), (true,1), (true,2), (true,4), (true,41), (true,42), (true,79)] :=
  resolution 7 (pair12 χ h).1 (step391 χ h) (by rfl)

private theorem step393 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,81), (false,71), (true,70), (true,79)] :=
  resolution 61 (pair184 χ h).1 (pair187 χ h).2 (by rfl)

private theorem step394 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,81), (false,72), (false,71), (true,79)] :=
  resolution 70 (step393 χ h) (pair155 χ h).2 (by rfl)

private theorem step395 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,81), (false,71), (true,64), (true,68), (true,79)] :=
  resolution 72 (pair159 χ h).1 (step394 χ h) (by rfl)

private theorem step396 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,81), (true,64), (true,65), (true,68), (true,79)] :=
  resolution 71 (pair157 χ h).1 (step395 χ h) (by rfl)

private theorem step397 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,81), (false,55), (true,64), (true,65), (true,79)] :=
  resolution 68 (step396 χ h) (pair191 χ h).2 (by rfl)

private theorem step398 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,81), (false,73), (false,55), (true,65), (true,79)] :=
  resolution 64 (step397 χ h) (pair176 χ h).2 (by rfl)

private theorem step399 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,81), (false,73), (true,65), (true,75), (true,79)] :=
  resolution 55 (pair179 χ h).1 (step398 χ h) (by rfl)

private theorem step400 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,81), (false,73), (false,38), (false,11), (true,75), (true,79)] :=
  resolution 65 (step399 χ h) (pair209 χ h).2 (by rfl)

private theorem step401 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,81), (false,73), (false,38), (true,1), (true,21), (true,75), (true,79)] :=
  resolution 11 (pair51 χ h).1 (step400 χ h) (by rfl)

private theorem step402 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,81), (false,73), (false,38), (false,27), (false,24), (true,1), (true,75), (true,79)] :=
  resolution 21 (step401 χ h) (pair46 χ h).2 (by rfl)

private theorem step403 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,81), (false,73), (false,38), (false,27), (true,1), (true,22), (true,23), (true,75), (true,79)] :=
  resolution 24 (pair39 χ h).1 (step402 χ h) (by rfl)

private theorem step404 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,81), (false,73), (false,38), (false,27), (false,19), (true,1), (true,22), (true,75), (true,79)] :=
  resolution 23 (step403 χ h) (pair47 χ h).2 (by rfl)

private theorem step405 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,81), (false,73), (false,38), (false,27), (true,1), (true,22), (true,25), (true,75), (true,79)] :=
  resolution 19 (pair44 χ h).1 (step404 χ h) (by rfl)

private theorem step406 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,81), (false,73), (false,38), (false,27), (false,13), (false,4), (true,1), (true,25), (true,75), (true,79)] :=
  resolution 22 (step405 χ h) (pair52 χ h).2 (by rfl)

private theorem step407 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,81), (false,73), (false,38), (false,27), (false,4), (true,1), (true,25), (true,75), (true,79)] :=
  resolution 13 (pair60 χ h).1 (step406 χ h) (by rfl)

private theorem step408 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,81), (false,73), (false,38), (false,27), (false,26), (false,4), (true,1), (true,75), (true,79)] :=
  resolution 25 (step407 χ h) (pair43 χ h).2 (by rfl)

private theorem step409 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,81), (false,73), (false,38), (false,26), (false,4), (true,1), (true,14), (true,75), (true,79)] :=
  resolution 27 (pair63 χ h).1 (step408 χ h) (by rfl)

private theorem step410 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,81), (false,73), (false,38), (false,4), (true,1), (true,2), (true,14), (true,75), (true,79)] :=
  resolution 26 (pair61 χ h).1 (step409 χ h) (by rfl)

private theorem step411 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,15), (false,3), (true,19), (true,23)] :=
  resolution 27 (pair47 χ h).1 (pair62 χ h).2 (by rfl)

private theorem step412 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,25), (false,22), (false,15), (false,3), (true,23)] :=
  resolution 19 (step411 χ h) (pair44 χ h).2 (by rfl)

private theorem step413 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,22), (false,15), (false,3), (true,1), (true,13), (true,23)] :=
  resolution 25 (pair60 χ h).1 (step412 χ h) (by rfl)

private theorem step414 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,22), (false,3), (true,1), (true,6), (true,13), (true,23), (true,24)] :=
  resolution 15 (pair54 χ h).1 (step413 χ h) (by rfl)

private theorem step415 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,22), (false,4), (false,3), (true,1), (true,6), (true,23), (true,24)] :=
  resolution 13 (step414 χ h) (pair52 χ h).2 (by rfl)

private theorem step416 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,4), (false,3), (true,1), (true,6), (true,23), (true,24)] :=
  resolution 22 (pair39 χ h).1 (step415 χ h) (by rfl)

private theorem step417 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,14), (false,4), (false,3), (true,1), (true,6), (true,23)] :=
  resolution 24 (step416 χ h) (pair55 χ h).2 (by rfl)

private theorem step418 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,14), (false,5), (false,4), (false,3), (true,1), (true,6)] :=
  resolution 23 (step417 χ h) (pair53 χ h).2 (by rfl)

private theorem step419 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,81), (false,73), (false,38), (false,5), (false,4), (false,3), (true,1), (true,2), (true,6), (true,75), (true,79)] :=
  resolution 14 (step410 χ h) (step418 χ h) (by rfl)

private theorem step420 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,81), (false,73), (false,38), (false,5), (false,4), (false,3), (true,1), (true,2), (true,75), (true,79)] :=
  resolution 6 (step419 χ h) (pair7 χ h).2 (by rfl)

private theorem step421 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,81), (false,73), (false,38), (false,4), (false,3), (true,1), (true,2), (true,41), (true,75), (true,77), (true,79)] :=
  resolution 5 (pair245 χ h).1 (step420 χ h) (by rfl)

private theorem step422 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,81), (false,73), (false,4), (false,3), (true,1), (true,2), (true,41), (true,75), (true,77), (true,79)] :=
  resolution 38 (pair243 χ h).1 (step421 χ h) (by rfl)

private theorem step423 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,81), (false,78), (false,73), (false,4), (false,3), (true,1), (true,2), (true,41), (true,77), (true,79)] :=
  resolution 75 (step422 χ h) (pair174 χ h).2 (by rfl)

private theorem step424 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,81), (false,73), (false,4), (false,3), (true,1), (true,2), (true,41), (true,76), (true,77), (true,79)] :=
  resolution 78 (pair167 χ h).1 (step423 χ h) (by rfl)

private theorem step425 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,81), (false,73), (false,4), (false,3), (true,1), (true,2), (true,41), (true,76), (true,79)] :=
  resolution 77 (step424 χ h) (pair175 χ h).2 (by rfl)

private theorem step426 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,81), (false,4), (false,3), (true,1), (true,2), (true,41), (true,76), (true,79)] :=
  resolution 73 (pair172 χ h).1 (step425 χ h) (by rfl)

private theorem step427 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,81), (false,40), (false,4), (false,3), (true,1), (true,2), (true,41), (true,79)] :=
  resolution 76 (step426 χ h) (pair244 χ h).2 (by rfl)

private theorem step428 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,81), (false,40), (false,3), (true,1), (true,2), (true,41), (true,42), (true,79)] :=
  resolution 4 (step392 χ h) (step427 χ h) (by rfl)

private theorem step429 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,81), (false,40), (false,3), (true,1), (true,2), (true,41), (true,79)] :=
  resolution 42 (step428 χ h) (pair254 χ h).2 (by rfl)

private theorem step430 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,81), (false,3), (true,1), (true,2), (true,41), (true,79)] :=
  resolution 40 (pair252 χ h).1 (step429 χ h) (by rfl)

private theorem step431 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,81), (false,80), (false,3), (true,1), (true,2), (true,41)] :=
  resolution 79 (step430 χ h) (pair171 χ h).2 (by rfl)

private theorem step432 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,81), (false,3), (true,1), (true,2), (true,41)] :=
  resolution 80 (pair253 χ h).1 (step431 χ h) (by rfl)

private theorem step433 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,81), (true,1), (true,2), (true,41)] :=
  resolution 3 (pair3 χ h).1 (step432 χ h) (by rfl)

private theorem step434 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,64), (false,10), (true,40), (true,43)] :=
  resolution 37 (pair92 χ h).1 (pair208 χ h).2 (by rfl)

private theorem step435 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,64), (false,45), (false,44), (false,10), (true,40)] :=
  resolution 43 (step434 χ h) (pair91 χ h).2 (by rfl)

private theorem step436 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,64), (false,44), (false,10), (true,36), (true,40), (true,54)] :=
  resolution 45 (pair122 χ h).1 (step435 χ h) (by rfl)

private theorem step437 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,64), (false,63), (false,44), (false,10), (false,9), (true,40), (true,54)] :=
  resolution 36 (step436 χ h) (pair202 χ h).2 (by rfl)

private theorem step438 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,63), (false,44), (false,10), (false,9), (true,40), (true,54), (true,55), (true,73)] :=
  resolution 64 (pair176 χ h).1 (step437 χ h) (by rfl)

private theorem step439 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,79), (false,76), (false,63), (false,44), (false,10), (false,9), (true,40), (true,54), (true,55)] :=
  resolution 73 (step438 χ h) (pair172 χ h).2 (by rfl)

private theorem step440 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,79), (false,63), (false,44), (false,10), (false,9), (true,40), (true,54), (true,55), (true,77), (true,78)] :=
  resolution 76 (pair167 χ h).1 (step439 χ h) (by rfl)

private theorem step441 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,79), (false,68), (false,63), (false,59), (false,44), (false,10), (false,9), (true,40), (true,54), (true,55), (true,78)] :=
  resolution 77 (step440 χ h) (pair181 χ h).2 (by rfl)

private theorem step442 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,79), (false,68), (false,63), (false,44), (false,10), (false,9), (true,5), (true,32), (true,40), (true,54), (true,55), (true,78)] :=
  resolution 59 (pair197 χ h).1 (step441 χ h) (by rfl)

private theorem step443 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,79), (false,68), (false,63), (false,44), (false,10), (true,1), (true,5), (true,32), (true,40), (true,54), (true,55), (true,78)] :=
  resolution 9 (pair15 χ h).1 (step442 χ h) (by rfl)

private theorem step444 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,81), (false,73), (true,76), (true,78)] :=
  resolution 77 (pair167 χ h).1 (pair175 χ h).2 (by rfl)

private theorem step445 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,81), (false,79), (false,73), (true,78)] :=
  resolution 76 (step444 χ h) (pair172 χ h).2 (by rfl)

private theorem step446 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,81), (false,79), (true,55), (true,64), (true,78)] :=
  resolution 73 (pair176 χ h).1 (step445 χ h) (by rfl)

private theorem step447 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,81), (false,79), (false,37), (false,10), (true,55), (true,78)] :=
  resolution 64 (step446 χ h) (pair208 χ h).2 (by rfl)

private theorem step448 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,81), (false,79), (false,10), (true,40), (true,43), (true,55), (true,78)] :=
  resolution 37 (pair92 χ h).1 (step447 χ h) (by rfl)

private theorem step449 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,81), (false,79), (false,45), (false,44), (false,10), (true,40), (true,55), (true,78)] :=
  resolution 43 (step448 χ h) (pair91 χ h).2 (by rfl)

private theorem step450 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,81), (false,79), (false,44), (false,10), (true,36), (true,40), (true,54), (true,55), (true,78)] :=
  resolution 45 (pair122 χ h).1 (step449 χ h) (by rfl)

private theorem step451 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,81), (false,79), (false,63), (false,44), (false,10), (false,9), (true,40), (true,54), (true,55), (true,78)] :=
  resolution 36 (step450 χ h) (pair202 χ h).2 (by rfl)

private theorem step452 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,81), (false,79), (false,63), (false,44), (false,10), (true,7), (true,8), (true,40), (true,54), (true,55), (true,78)] :=
  resolution 9 (pair11 χ h).1 (step451 χ h) (by rfl)

private theorem step453 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,81), (false,79), (false,63), (false,44), (false,10), (false,5), (false,2), (true,7), (true,40), (true,54), (true,55), (true,78)] :=
  resolution 8 (step452 χ h) (pair13 χ h).2 (by rfl)

private theorem step454 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,81), (false,79), (false,68), (false,63), (false,44), (false,10), (false,2), (true,1), (true,7), (true,32), (true,40), (true,54), (true,55), (true,78)] :=
  resolution 5 (step443 χ h) (step453 χ h) (by rfl)

private theorem step455 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,81), (false,68), (false,63), (false,44), (false,10), (false,2), (true,1), (true,7), (true,32), (true,40), (true,54), (true,55), (true,78)] :=
  resolution 79 (pair252 χ h).1 (step454 χ h) (by rfl)

private theorem step456 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,81), (false,57), (true,66), (true,72)] :=
  resolution 69 (pair158 χ h).1 (pair190 χ h).2 (by rfl)

private theorem step457 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,81), (false,75), (false,57), (true,72)] :=
  resolution 66 (step456 χ h) (pair178 χ h).2 (by rfl)

private theorem step458 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,81), (false,75), (true,55), (true,56), (true,72)] :=
  resolution 57 (pair131 χ h).1 (step457 χ h) (by rfl)

private theorem step459 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,81), (false,75), (false,29), (false,2), (true,55), (true,72)] :=
  resolution 56 (step458 χ h) (pair193 χ h).2 (by rfl)

private theorem step460 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,81), (false,75), (false,2), (true,38), (true,47), (true,55), (true,72)] :=
  resolution 29 (pair113 χ h).1 (step459 χ h) (by rfl)

private theorem step461 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,81), (false,75), (false,53), (false,50), (false,2), (true,38), (true,55), (true,72)] :=
  resolution 47 (step460 χ h) (pair109 χ h).2 (by rfl)

private theorem step462 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,81), (false,75), (false,50), (false,2), (true,38), (true,52), (true,54), (true,55), (true,72)] :=
  resolution 53 (pair107 χ h).1 (step461 χ h) (by rfl)

private theorem step463 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,81), (false,75), (false,50), (false,40), (false,28), (false,2), (true,38), (true,54), (true,55), (true,72)] :=
  resolution 52 (step462 χ h) (pair124 χ h).2 (by rfl)

private theorem step464 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,81), (false,75), (false,68), (false,63), (false,50), (false,44), (false,28), (false,10), (false,2), (true,1), (true,7), (true,32), (true,38), (true,54), (true,55), (true,72), (true,78)] :=
  resolution 40 (step455 χ h) (step463 χ h) (by rfl)

private theorem step465 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,81), (false,75), (false,68), (false,63), (false,50), (false,44), (false,28), (false,10), (false,2), (true,1), (true,32), (true,38), (true,54), (true,55), (true,72), (true,78)] :=
  resolution 7 (step464 χ h) (pair251 χ h).2 (by rfl)

private theorem step466 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,81), (false,75), (false,68), (false,63), (false,50), (false,44), (false,28), (false,10), (false,2), (true,1), (true,32), (true,38), (true,54), (true,55), (true,72)] :=
  resolution 78 (step465 χ h) (pair174 χ h).2 (by rfl)

private theorem step467 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,81), (false,68), (false,63), (false,50), (false,44), (false,28), (false,10), (false,2), (true,1), (true,32), (true,38), (true,54), (true,55), (true,72)] :=
  resolution 75 (pair243 χ h).1 (step466 χ h) (by rfl)

private theorem step468 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,81), (false,68), (false,63), (false,50), (false,28), (false,10), (false,2), (true,1), (true,32), (true,38), (true,41), (true,54), (true,55), (true,72)] :=
  resolution 44 (pair93 χ h).1 (step467 χ h) (by rfl)

private theorem step469 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,56), (false,2), (true,1), (true,57)] :=
  resolution 29 (pair195 χ h).1 (pair193 χ h).2 (by rfl)

private theorem step470 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,2), (true,1), (true,55), (true,57)] :=
  resolution 56 (pair131 χ h).1 (step469 χ h) (by rfl)

private theorem step471 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,81), (false,69), (false,2), (true,1), (true,55)] :=
  resolution 57 (step470 χ h) (pair190 χ h).2 (by rfl)

private theorem step472 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,81), (false,2), (true,1), (true,55), (true,66), (true,72)] :=
  resolution 69 (pair158 χ h).1 (step471 χ h) (by rfl)

private theorem step473 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,81), (false,38), (false,10), (false,2), (true,1), (true,55), (true,72)] :=
  resolution 66 (step472 χ h) (pair211 χ h).2 (by rfl)

private theorem step474 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,81), (false,68), (false,63), (false,50), (false,28), (false,10), (false,2), (true,1), (true,32), (true,41), (true,54), (true,55), (true,72)] :=
  resolution 38 (step468 χ h) (step473 χ h) (by rfl)

private theorem step475 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,81), (false,68), (false,63), (false,50), (false,28), (false,2), (true,1), (true,32), (true,41), (true,54), (true,55), (true,72)] :=
  resolution 10 (pair223 χ h).1 (step474 χ h) (by rfl)

private theorem step476 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,81), (false,68), (false,63), (false,50), (false,28), (false,2), (true,1), (true,32), (true,41), (true,54), (true,55)] :=
  resolution 72 (step475 χ h) (pair186 χ h).2 (by rfl)

private theorem step477 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,81), (false,68), (false,50), (false,28), (false,2), (true,1), (true,32), (true,41), (true,54), (true,55)] :=
  resolution 63 (pair207 χ h).1 (step476 χ h) (by rfl)

private theorem step478 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,81), (false,68), (false,28), (false,2), (true,1), (true,32), (true,41), (true,54), (true,55)] :=
  resolution 50 (pair117 χ h).1 (step477 χ h) (by rfl)

private theorem step479 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,81), (false,75), (true,1), (true,29), (true,72)] :=
  resolution 57 (pair195 χ h).1 (step457 χ h) (by rfl)

private theorem step480 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,81), (false,75), (false,56), (false,2), (true,1), (true,72)] :=
  resolution 29 (step479 χ h) (pair193 χ h).2 (by rfl)

private theorem step481 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,81), (false,56), (false,2), (true,1), (true,55), (true,65), (true,72)] :=
  resolution 75 (pair179 χ h).1 (step480 χ h) (by rfl)

private theorem step482 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,81), (false,71), (false,68), (false,56), (false,2), (true,1), (true,55), (true,72)] :=
  resolution 65 (step481 χ h) (pair157 χ h).2 (by rfl)

private theorem step483 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,81), (false,68), (false,56), (false,2), (true,1), (true,55), (true,62), (true,72), (true,80)] :=
  resolution 71 (pair185 χ h).1 (step482 χ h) (by rfl)

private theorem step484 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,81), (false,68), (false,56), (false,2), (true,1), (true,55), (true,62), (true,72)] :=
  resolution 80 (step483 χ h) (pair189 χ h).2 (by rfl)

private theorem step485 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,81), (false,68), (false,63), (false,56), (false,2), (true,1), (true,55), (true,62)] :=
  resolution 72 (step484 χ h) (pair186 χ h).2 (by rfl)

private theorem step486 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,81), (false,68), (false,56), (false,2), (true,1), (true,55), (true,59), (true,62)] :=
  resolution 63 (pair143 χ h).1 (step485 χ h) (by rfl)

private theorem step487 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,81), (false,68), (false,2), (true,1), (true,55), (true,59), (true,62)] :=
  resolution 56 (pair141 χ h).1 (step486 χ h) (by rfl)

private theorem step488 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,81), (false,68), (false,32), (false,5), (false,2), (true,1), (true,55), (true,62)] :=
  resolution 59 (step487 χ h) (pair197 χ h).2 (by rfl)

private theorem step489 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,81), (false,68), (false,32), (false,2), (true,1), (true,9), (true,55), (true,62)] :=
  resolution 5 (pair15 χ h).1 (step488 χ h) (by rfl)

private theorem step490 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,81), (false,68), (false,45), (false,32), (false,2), (true,1), (true,55), (true,62)] :=
  resolution 9 (step489 χ h) (pair250 χ h).2 (by rfl)

private theorem step491 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,81), (false,68), (false,45), (false,32), (false,2), (true,1), (true,55)] :=
  resolution 62 (step490 χ h) (pair205 χ h).2 (by rfl)

private theorem step492 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,81), (false,68), (false,32), (false,2), (true,1), (true,36), (true,54), (true,55)] :=
  resolution 45 (pair122 χ h).1 (step491 χ h) (by rfl)

private theorem step493 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,81), (false,68), (false,32), (false,28), (false,2), (true,1), (true,54), (true,55)] :=
  resolution 36 (step492 χ h) (pair79 χ h).2 (by rfl)

private theorem step494 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,81), (false,68), (false,28), (false,2), (true,1), (true,41), (true,54), (true,55)] :=
  resolution 32 (step478 χ h) (step493 χ h) (by rfl)

private theorem step495 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,81), (false,68), (false,28), (false,27), (false,2), (true,1), (true,41), (true,55)] :=
  resolution 54 (step494 χ h) (pair234 χ h).2 (by rfl)

private theorem step496 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,81), (false,68), (false,27), (false,2), (true,1), (true,41), (true,55)] :=
  resolution 28 (pair192 χ h).1 (step495 χ h) (by rfl)

private theorem step497 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,81), (false,68), (false,27), (false,2), (true,1), (true,41)] :=
  resolution 55 (step496 χ h) (pair191 χ h).2 (by rfl)

private theorem step498 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,81), (false,27), (false,2), (true,1), (true,14), (true,41)] :=
  resolution 68 (pair213 χ h).1 (step497 χ h) (by rfl)

private theorem step499 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,81), (false,2), (true,1), (true,14), (true,41)] :=
  resolution 27 (pair63 χ h).1 (step498 χ h) (by rfl)

private theorem step500 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,27), (false,7), (true,8), (true,26)] :=
  resolution 17 (pair57 χ h).1 (pair59 χ h).2 (by rfl)

private theorem step501 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,7), (true,8), (true,19), (true,23), (true,26)] :=
  resolution 27 (pair47 χ h).1 (step500 χ h) (by rfl)

private theorem step502 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,21), (false,20), (false,7), (true,8), (true,23), (true,26)] :=
  resolution 19 (step501 χ h) (pair35 χ h).2 (by rfl)

private theorem step503 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,20), (false,7), (true,1), (true,8), (true,11), (true,23), (true,26)] :=
  resolution 21 (pair51 χ h).1 (step502 χ h) (by rfl)

private theorem step504 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,20), (false,7), (false,2), (true,1), (true,8), (true,23), (true,26)] :=
  resolution 11 (step503 χ h) (pair49 χ h).2 (by rfl)

private theorem step505 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,7), (false,2), (true,1), (true,8), (true,23), (true,26)] :=
  resolution 20 (pair45 χ h).1 (step504 χ h) (by rfl)

private theorem step506 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,14), (false,7), (false,5), (false,2), (true,1), (true,8), (true,26)] :=
  resolution 23 (step505 χ h) (pair53 χ h).2 (by rfl)

private theorem step507 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,14), (false,7), (false,5), (false,2), (true,1), (true,26)] :=
  resolution 8 (step506 χ h) (pair13 χ h).2 (by rfl)

private theorem step508 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,14), (false,7), (false,2), (true,1), (true,26), (true,41), (true,77)] :=
  resolution 5 (pair245 χ h).1 (step507 χ h) (by rfl)

private theorem step509 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,81), (false,73), (false,14), (false,7), (false,2), (true,1), (true,26), (true,41)] :=
  resolution 77 (step508 χ h) (pair175 χ h).2 (by rfl)

private theorem step510 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,81), (false,14), (false,7), (false,2), (true,1), (true,26), (true,41), (true,74), (true,75)] :=
  resolution 73 (pair163 χ h).1 (step509 χ h) (by rfl)

private theorem step511 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,81), (false,38), (false,14), (false,7), (false,2), (true,1), (true,26), (true,41), (true,75)] :=
  resolution 74 (step510 χ h) (pair241 χ h).2 (by rfl)

private theorem step512 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,81), (false,14), (false,7), (false,2), (true,1), (true,26), (true,41), (true,75)] :=
  resolution 38 (pair243 χ h).1 (step511 χ h) (by rfl)

private theorem step513 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,81), (false,78), (false,14), (false,7), (false,2), (true,1), (true,26), (true,41)] :=
  resolution 75 (step512 χ h) (pair174 χ h).2 (by rfl)

private theorem step514 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,81), (false,14), (false,7), (false,2), (true,1), (true,4), (true,26), (true,41)] :=
  resolution 78 (pair247 χ h).1 (step513 χ h) (by rfl)

private theorem step515 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,81), (false,14), (false,2), (true,1), (true,4), (true,26), (true,41)] :=
  resolution 7 (pair12 χ h).1 (step514 χ h) (by rfl)

private theorem step516 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,14), (false,7), (false,5), (true,8), (true,19), (true,26)] :=
  resolution 23 (step501 χ h) (pair53 χ h).2 (by rfl)

private theorem step517 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,14), (false,5), (true,8), (true,9), (true,19), (true,26)] :=
  resolution 7 (pair11 χ h).1 (step516 χ h) (by rfl)

private theorem step518 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,14), (false,5), (false,2), (true,9), (true,19), (true,26)] :=
  resolution 8 (step517 χ h) (pair13 χ h).2 (by rfl)

private theorem step519 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,14), (false,2), (true,1), (true,9), (true,19), (true,26)] :=
  resolution 5 (pair15 χ h).1 (step518 χ h) (by rfl)

private theorem step520 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,81), (false,45), (false,14), (false,2), (true,1), (true,19), (true,26)] :=
  resolution 9 (step519 χ h) (pair250 χ h).2 (by rfl)

private theorem step521 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,81), (false,50), (false,45), (false,14), (false,2), (true,1), (true,26)] :=
  resolution 19 (step520 χ h) (pair239 χ h).2 (by rfl)

private theorem step522 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,81), (false,50), (false,14), (false,2), (true,1), (true,18), (true,26), (true,72)] :=
  resolution 45 (pair218 χ h).1 (step521 χ h) (by rfl)

private theorem step523 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,81), (false,50), (false,14), (false,10), (false,2), (true,1), (true,26), (true,72)] :=
  resolution 18 (step522 χ h) (pair31 χ h).2 (by rfl)

private theorem step524 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,81), (false,50), (false,14), (false,2), (true,1), (true,26), (true,41), (true,72)] :=
  resolution 10 (pair223 χ h).1 (step523 χ h) (by rfl)

private theorem step525 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,81), (false,63), (false,50), (false,14), (false,2), (true,1), (true,26), (true,41)] :=
  resolution 72 (step524 χ h) (pair186 χ h).2 (by rfl)

private theorem step526 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,81), (false,50), (false,14), (false,2), (true,1), (true,26), (true,32), (true,41)] :=
  resolution 63 (pair207 χ h).1 (step525 χ h) (by rfl)

private theorem step527 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,81), (false,14), (false,2), (true,1), (true,26), (true,32), (true,41)] :=
  resolution 50 (pair117 χ h).1 (step526 χ h) (by rfl)

private theorem step528 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,81), (false,57), (true,60), (true,78)] :=
  resolution 69 (pair182 χ h).1 (pair190 χ h).2 (by rfl)

private theorem step529 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,81), (false,77), (false,76), (false,57), (true,60)] :=
  resolution 78 (step528 χ h) (pair167 χ h).2 (by rfl)

private theorem step530 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,81), (false,77), (false,57), (true,60), (true,73), (true,79)] :=
  resolution 76 (pair172 χ h).1 (step529 χ h) (by rfl)

private theorem step531 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,81), (false,80), (false,77), (false,57), (true,60), (true,73)] :=
  resolution 79 (step530 χ h) (pair171 χ h).2 (by rfl)

private theorem step532 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,81), (false,77), (false,57), (true,60), (true,62), (true,71), (true,73)] :=
  resolution 80 (pair185 χ h).1 (step531 χ h) (by rfl)

private theorem step533 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,81), (false,77), (false,61), (false,57), (true,60), (true,62), (true,73)] :=
  resolution 71 (step532 χ h) (pair187 χ h).2 (by rfl)

private theorem step534 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,81), (false,77), (false,61), (true,60), (true,62), (true,63), (true,73)] :=
  resolution 57 (pair142 χ h).1 (step533 χ h) (by rfl)

private theorem step535 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,81), (false,77), (true,60), (true,62), (true,63), (true,73)] :=
  resolution 61 (pair139 χ h).1 (step534 χ h) (by rfl)

private theorem step536 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,81), (false,77), (false,72), (true,60), (true,62), (true,73)] :=
  resolution 63 (step535 χ h) (pair186 χ h).2 (by rfl)

private theorem step537 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,81), (false,77), (true,10), (true,41), (true,60), (true,62), (true,73)] :=
  resolution 72 (pair223 χ h).1 (step536 χ h) (by rfl)

private theorem step538 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,81), (false,61), (true,62), (true,80)] :=
  resolution 71 (pair185 χ h).1 (pair187 χ h).2 (by rfl)

private theorem step539 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,81), (false,79), (false,61), (true,62)] :=
  resolution 80 (step538 χ h) (pair171 χ h).2 (by rfl)

private theorem step540 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,81), (false,61), (true,62), (true,73), (true,76)] :=
  resolution 79 (pair172 χ h).1 (step539 χ h) (by rfl)

private theorem step541 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,81), (false,78), (false,77), (false,61), (true,62), (true,73)] :=
  resolution 76 (step540 χ h) (pair167 χ h).2 (by rfl)

private theorem step542 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,81), (false,77), (false,61), (true,58), (true,62), (true,68), (true,73)] :=
  resolution 78 (pair183 χ h).1 (step541 χ h) (by rfl)

private theorem step543 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,81), (false,77), (false,61), (false,55), (true,62), (true,68), (true,73)] :=
  resolution 58 (step542 χ h) (pair140 χ h).2 (by rfl)

private theorem step544 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,81), (false,77), (false,55), (true,62), (true,63), (true,68), (true,73)] :=
  resolution 61 (pair139 χ h).1 (step543 χ h) (by rfl)

private theorem step545 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,81), (false,77), (false,72), (false,55), (true,62), (true,68), (true,73)] :=
  resolution 63 (step544 χ h) (pair186 χ h).2 (by rfl)

private theorem step546 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,81), (false,77), (false,55), (true,62), (true,64), (true,68), (true,73)] :=
  resolution 72 (pair159 χ h).1 (step545 χ h) (by rfl)

private theorem step547 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,81), (false,77), (false,55), (true,62), (true,64), (true,73)] :=
  resolution 68 (step546 χ h) (pair191 χ h).2 (by rfl)

private theorem step548 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,81), (false,77), (true,62), (true,64), (true,73)] :=
  resolution 55 (pair176 χ h).1 (step547 χ h) (by rfl)

private theorem step549 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,81), (false,77), (false,37), (false,10), (true,62), (true,73)] :=
  resolution 64 (step548 χ h) (pair208 χ h).2 (by rfl)

private theorem step550 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,81), (false,77), (false,37), (true,41), (true,60), (true,62), (true,73)] :=
  resolution 10 (step537 χ h) (step549 χ h) (by rfl)

private theorem step551 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,81), (false,77), (true,1), (true,41), (true,60), (true,62), (true,73)] :=
  resolution 37 (pair240 χ h).1 (step550 χ h) (by rfl)

private theorem step552 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,81), (false,77), (true,1), (true,41), (true,60), (true,62)] :=
  resolution 73 (step551 χ h) (pair175 χ h).2 (by rfl)

private theorem step553 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,81), (true,1), (true,5), (true,41), (true,60), (true,62)] :=
  resolution 77 (pair245 χ h).1 (step552 χ h) (by rfl)

private theorem step554 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,68), (false,58), (true,60), (true,69)] :=
  resolution 78 (pair182 χ h).1 (pair183 χ h).2 (by rfl)

private theorem step555 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,58), (true,60), (true,64), (true,69), (true,72)] :=
  resolution 68 (pair159 χ h).1 (step554 χ h) (by rfl)

private theorem step556 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,66), (false,65), (false,58), (true,60), (true,69), (true,72)] :=
  resolution 64 (step555 χ h) (pair147 χ h).2 (by rfl)

private theorem step557 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,66), (false,58), (true,55), (true,60), (true,69), (true,72), (true,75)] :=
  resolution 65 (pair179 χ h).1 (step556 χ h) (by rfl)

private theorem step558 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,66), (false,58), (false,57), (true,55), (true,60), (true,69), (true,72)] :=
  resolution 75 (step557 χ h) (pair178 χ h).2 (by rfl)

private theorem step559 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,58), (false,57), (true,55), (true,60), (true,69), (true,72)] :=
  resolution 66 (pair158 χ h).1 (step558 χ h) (by rfl)

private theorem step560 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,81), (false,58), (false,57), (true,55), (true,60), (true,72)] :=
  resolution 69 (step559 χ h) (pair190 χ h).2 (by rfl)

private theorem step561 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,81), (false,63), (false,58), (false,57), (true,55), (true,60)] :=
  resolution 72 (step560 χ h) (pair186 χ h).2 (by rfl)

private theorem step562 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,81), (false,58), (false,57), (true,55), (true,59), (true,60)] :=
  resolution 63 (pair143 χ h).1 (step561 χ h) (by rfl)

private theorem step563 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,81), (false,58), (false,57), (false,56), (true,59), (true,60)] :=
  resolution 55 (step562 χ h) (pair131 χ h).2 (by rfl)

private theorem step564 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,81), (false,58), (false,56), (true,1), (true,29), (true,59), (true,60)] :=
  resolution 57 (pair195 χ h).1 (step563 χ h) (by rfl)

private theorem step565 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,81), (false,58), (false,56), (false,2), (true,1), (true,59), (true,60)] :=
  resolution 29 (step564 χ h) (pair193 χ h).2 (by rfl)

private theorem step566 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,81), (false,58), (false,2), (true,1), (true,59), (true,60), (true,62)] :=
  resolution 56 (pair141 χ h).1 (step565 χ h) (by rfl)

private theorem step567 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,81), (false,2), (true,1), (true,59), (true,60), (true,62)] :=
  resolution 58 (pair135 χ h).1 (step566 χ h) (by rfl)

private theorem step568 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,81), (false,32), (false,5), (false,2), (true,1), (true,60), (true,62)] :=
  resolution 59 (step567 χ h) (pair197 χ h).2 (by rfl)

private theorem step569 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,81), (false,32), (false,2), (true,1), (true,41), (true,60), (true,62)] :=
  resolution 5 (step553 χ h) (step568 χ h) (by rfl)

private theorem step570 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,81), (false,32), (false,2), (true,1), (true,41), (true,60)] :=
  resolution 62 (step569 χ h) (pair205 χ h).2 (by rfl)

private theorem step571 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,81), (false,32), (false,4), (false,2), (true,1), (true,41)] :=
  resolution 60 (step570 χ h) (pair199 χ h).2 (by rfl)

private theorem step572 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,81), (false,14), (false,4), (false,2), (true,1), (true,26), (true,41)] :=
  resolution 32 (step527 χ h) (step571 χ h) (by rfl)

private theorem step573 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,81), (false,14), (false,2), (true,1), (true,26), (true,41)] :=
  resolution 4 (step515 χ h) (step572 χ h) (by rfl)

private theorem step574 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,81), (false,14), (false,2), (true,1), (true,41)] :=
  resolution 26 (step573 χ h) (pair61 χ h).2 (by rfl)

private theorem step575 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,81), (false,2), (true,1), (true,41)] :=
  resolution 14 (step499 χ h) (step574 χ h) (by rfl)

private theorem step576 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,81), (true,1), (true,41)] :=
  resolution 2 (step433 χ h) (step575 χ h) (by rfl)

private theorem step577 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(true,1), (true,41)] :=
  resolution 81 (pair255 χ h).1 (step576 χ h) (by rfl)

private theorem step578 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,68), (false,63), (false,58), (false,57), (true,69)] :=
  resolution 60 (step554 χ h) (pair142 χ h).2 (by rfl)

private theorem step579 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,68), (false,63), (false,57), (true,55), (true,61), (true,69)] :=
  resolution 58 (pair140 χ h).1 (step578 χ h) (by rfl)

private theorem step580 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,68), (false,63), (false,62), (false,57), (true,55), (true,69)] :=
  resolution 61 (step579 χ h) (pair139 χ h).2 (by rfl)

private theorem step581 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,68), (false,62), (false,57), (true,55), (true,59), (true,69)] :=
  resolution 63 (pair143 χ h).1 (step580 χ h) (by rfl)

private theorem step582 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,68), (false,62), (false,57), (false,56), (true,55), (true,69)] :=
  resolution 59 (step581 χ h) (pair141 χ h).2 (by rfl)

private theorem step583 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,68), (false,57), (false,56), (true,55), (true,69), (true,71), (true,80)] :=
  resolution 62 (pair185 χ h).1 (step582 χ h) (by rfl)

private theorem step584 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,68), (false,57), (false,56), (false,41), (false,11), (true,55), (true,69), (true,80)] :=
  resolution 71 (step583 χ h) (pair221 χ h).2 (by rfl)

private theorem step585 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,68), (false,57), (false,56), (false,41), (true,1), (true,21), (true,55), (true,69), (true,80)] :=
  resolution 11 (pair51 χ h).1 (step584 χ h) (by rfl)

private theorem step586 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,68), (false,57), (false,56), (false,41), (false,27), (false,24), (true,1), (true,55), (true,69), (true,80)] :=
  resolution 21 (step585 χ h) (pair46 χ h).2 (by rfl)

private theorem step587 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,68), (false,57), (false,56), (false,41), (false,27), (true,1), (true,4), (true,14), (true,55), (true,69), (true,80)] :=
  resolution 24 (pair55 χ h).1 (step586 χ h) (by rfl)

private theorem step588 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,68), (false,57), (false,56), (false,41), (false,27), (true,1), (true,22), (true,23), (true,55), (true,69), (true,80)] :=
  resolution 24 (pair39 χ h).1 (step586 χ h) (by rfl)

private theorem step589 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,68), (false,57), (false,56), (false,41), (false,27), (false,19), (true,1), (true,22), (true,55), (true,69), (true,80)] :=
  resolution 23 (step588 χ h) (pair47 χ h).2 (by rfl)

private theorem step590 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,68), (false,57), (false,56), (false,41), (false,27), (true,1), (true,22), (true,25), (true,55), (true,69), (true,80)] :=
  resolution 19 (pair44 χ h).1 (step589 χ h) (by rfl)

private theorem step591 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,68), (false,57), (false,56), (false,41), (false,27), (false,13), (false,4), (true,1), (true,25), (true,55), (true,69), (true,80)] :=
  resolution 22 (step590 χ h) (pair52 χ h).2 (by rfl)

private theorem step592 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,68), (false,57), (false,56), (false,41), (false,27), (false,13), (true,1), (true,14), (true,25), (true,55), (true,69), (true,80)] :=
  resolution 4 (step587 χ h) (step591 χ h) (by rfl)

private theorem step593 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,68), (false,57), (false,56), (false,41), (false,27), (false,13), (true,1), (true,14), (true,25), (true,55), (true,69)] :=
  resolution 80 (step592 χ h) (pair189 χ h).2 (by rfl)

private theorem step594 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,57), (false,56), (false,41), (false,27), (false,13), (true,1), (true,14), (true,25), (true,55), (true,69), (true,81)] :=
  resolution 68 (pair191 χ h).1 (step593 χ h) (by rfl)

private theorem step595 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,57), (false,56), (false,41), (false,27), (false,13), (true,1), (true,14), (true,25), (true,69), (true,81)] :=
  resolution 55 (step594 χ h) (pair131 χ h).2 (by rfl)

private theorem step596 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,57), (false,41), (false,27), (false,13), (true,1), (true,2), (true,14), (true,25), (true,29), (true,69), (true,81)] :=
  resolution 56 (pair193 χ h).1 (step595 χ h) (by rfl)

private theorem step597 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,57), (false,53), (false,41), (false,27), (false,13), (true,1), (true,2), (true,14), (true,25), (true,69), (true,81)] :=
  resolution 29 (step596 χ h) (pair125 χ h).2 (by rfl)

private theorem step598 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,57), (false,41), (false,27), (false,13), (true,1), (true,2), (true,14), (true,25), (true,69), (true,81)] :=
  resolution 53 (pair235 χ h).1 (step597 χ h) (by rfl)

private theorem step599 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,41), (false,27), (false,13), (true,1), (true,2), (true,14), (true,25), (true,69), (true,81)] :=
  resolution 57 (pair190 χ h).1 (step598 χ h) (by rfl)

private theorem step600 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,41), (false,27), (false,13), (true,1), (true,2), (true,14), (true,25), (true,81)] :=
  resolution 69 (step599 χ h) (pair215 χ h).2 (by rfl)

private theorem step601 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,41), (false,27), (true,1), (true,2), (true,14), (true,25), (true,81)] :=
  resolution 13 (pair60 χ h).1 (step600 χ h) (by rfl)

private theorem step602 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,41), (false,27), (false,26), (true,1), (true,2), (true,14), (true,81)] :=
  resolution 25 (step601 χ h) (pair43 χ h).2 (by rfl)

private theorem step603 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,41), (false,26), (true,1), (true,2), (true,14), (true,81)] :=
  resolution 27 (pair63 χ h).1 (step602 χ h) (by rfl)

private theorem step604 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,41), (true,1), (true,2), (true,14), (true,81)] :=
  resolution 26 (pair61 χ h).1 (step603 χ h) (by rfl)

private theorem step605 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,72), (false,66), (true,57), (true,81)] :=
  resolution 69 (pair190 χ h).1 (pair158 χ h).2 (by rfl)

private theorem step606 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,72), (true,57), (true,75), (true,81)] :=
  resolution 66 (pair178 χ h).1 (step605 χ h) (by rfl)

private theorem step609 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,41), (false,37), (true,43), (true,44)] :=
  resolution 45 (pair91 χ h).1 (pair95 χ h).2 (by rfl)

private theorem step610 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,41), (false,40), (false,37), (true,44)] :=
  resolution 43 (step609 χ h) (pair92 χ h).2 (by rfl)

private theorem step611 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,41), (false,40), (true,10), (true,44), (true,64)] :=
  resolution 37 (pair208 χ h).1 (step610 χ h) (by rfl)

private theorem step612 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,73), (false,55), (false,41), (false,40), (true,10), (true,44)] :=
  resolution 64 (step611 χ h) (pair176 χ h).2 (by rfl)

private theorem step613 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,55), (false,41), (false,40), (true,10), (true,44), (true,76), (true,79)] :=
  resolution 73 (pair172 χ h).1 (step612 χ h) (by rfl)

private theorem step614 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,78), (false,77), (false,55), (false,41), (false,40), (true,10), (true,44), (true,79)] :=
  resolution 76 (step613 χ h) (pair167 χ h).2 (by rfl)

private theorem step615 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,78), (false,55), (false,41), (false,40), (true,10), (true,44), (true,59), (true,68), (true,79)] :=
  resolution 77 (pair181 χ h).1 (step614 χ h) (by rfl)

private theorem step616 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,78), (false,55), (false,41), (false,40), (false,32), (false,5), (true,10), (true,44), (true,68), (true,79)] :=
  resolution 59 (step615 χ h) (pair197 χ h).2 (by rfl)

private theorem step617 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,78), (false,55), (false,41), (false,40), (false,32), (false,7), (true,1), (true,2), (true,10), (true,44), (true,68), (true,79)] :=
  resolution 5 (step360 χ h) (step616 χ h) (by rfl)

private theorem step618 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,78), (false,55), (false,41), (false,32), (false,7), (true,1), (true,2), (true,10), (true,44), (true,68), (true,79)] :=
  resolution 40 (pair252 χ h).1 (step617 χ h) (by rfl)

private theorem step619 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,41), (false,29), (true,47), (true,50)] :=
  resolution 53 (pair109 χ h).1 (pair125 χ h).2 (by rfl)

private theorem step620 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,41), (false,38), (false,29), (true,50)] :=
  resolution 47 (step619 χ h) (pair113 χ h).2 (by rfl)

private theorem step621 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,41), (false,38), (true,2), (true,50), (true,56)] :=
  resolution 29 (pair193 χ h).1 (step620 χ h) (by rfl)

private theorem step622 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,57), (false,55), (false,41), (false,38), (true,2), (true,50)] :=
  resolution 56 (step621 χ h) (pair131 χ h).2 (by rfl)

private theorem step623 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,55), (false,41), (false,38), (true,2), (true,50), (true,66), (true,75)] :=
  resolution 57 (pair178 χ h).1 (step622 χ h) (by rfl)

private theorem step624 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,72), (false,69), (false,55), (false,41), (false,38), (true,2), (true,50), (true,75)] :=
  resolution 66 (step623 χ h) (pair158 χ h).2 (by rfl)

private theorem step625 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,72), (false,55), (false,41), (false,38), (true,2), (true,50), (true,67), (true,68), (true,75)] :=
  resolution 69 (pair151 χ h).1 (step624 χ h) (by rfl)

private theorem step626 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,79), (false,72), (false,55), (false,41), (false,38), (true,2), (true,50), (true,68), (true,75)] :=
  resolution 67 (step625 χ h) (pair188 χ h).2 (by rfl)

private theorem step627 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,78), (false,72), (false,55), (false,41), (false,38), (false,32), (false,7), (true,1), (true,2), (true,10), (true,44), (true,50), (true,68), (true,75)] :=
  resolution 79 (step618 χ h) (step626 χ h) (by rfl)

private theorem step628 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,78), (false,72), (false,55), (false,41), (false,38), (false,32), (true,1), (true,2), (true,4), (true,10), (true,44), (true,50), (true,68), (true,75)] :=
  resolution 7 (pair12 χ h).1 (step627 χ h) (by rfl)

private theorem step629 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,78), (false,72), (false,55), (false,41), (false,38), (false,32), (true,1), (true,2), (true,10), (true,44), (true,50), (true,68), (true,75)] :=
  resolution 4 (step628 χ h) (pair247 χ h).2 (by rfl)

private theorem step630 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,78), (false,72), (false,55), (false,41), (false,38), (false,32), (true,1), (true,2), (true,10), (true,50), (true,68), (true,75)] :=
  resolution 44 (step629 χ h) (pair93 χ h).2 (by rfl)

private theorem step631 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,78), (false,72), (false,55), (false,41), (false,32), (true,1), (true,2), (true,10), (true,50), (true,68), (true,75)] :=
  resolution 38 (pair243 χ h).1 (step630 χ h) (by rfl)

private theorem step632 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,72), (false,55), (false,41), (false,32), (true,1), (true,2), (true,10), (true,50), (true,68), (true,75), (true,81)] :=
  resolution 78 (pair174 χ h).1 (step631 χ h) (by rfl)

private theorem step633 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,20), (false,19), (true,1), (true,11)] :=
  resolution 21 (pair51 χ h).1 (pair35 χ h).2 (by rfl)

private theorem step634 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,19), (true,1), (true,2), (true,11)] :=
  resolution 20 (pair49 χ h).1 (step633 χ h) (by rfl)

private theorem step635 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,71), (false,41), (false,19), (true,1), (true,2)] :=
  resolution 11 (step634 χ h) (pair221 χ h).2 (by rfl)

private theorem step636 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,41), (false,19), (true,1), (true,2), (true,65), (true,68)] :=
  resolution 71 (pair157 χ h).1 (step635 χ h) (by rfl)

private theorem step637 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,75), (false,55), (false,41), (false,19), (true,1), (true,2), (true,68)] :=
  resolution 65 (step636 χ h) (pair179 χ h).2 (by rfl)

private theorem step638 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,72), (false,55), (false,41), (false,32), (false,19), (true,1), (true,2), (true,10), (true,50), (true,68), (true,81)] :=
  resolution 75 (step632 χ h) (step637 χ h) (by rfl)

private theorem step639 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,72), (false,55), (false,41), (false,32), (true,1), (true,2), (true,10), (true,50), (true,68), (true,81)] :=
  resolution 19 (pair48 χ h).1 (step638 χ h) (by rfl)

private theorem step640 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,72), (false,55), (false,41), (false,32), (true,1), (true,2), (true,50), (true,68), (true,81)] :=
  resolution 10 (step639 χ h) (pair223 χ h).2 (by rfl)

private theorem step641 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,72), (false,55), (false,41), (false,32), (true,1), (true,2), (true,68), (true,81)] :=
  resolution 50 (step640 χ h) (pair117 χ h).2 (by rfl)

private theorem step642 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,72), (false,55), (false,41), (true,1), (true,2), (true,63), (true,68), (true,81)] :=
  resolution 32 (pair207 χ h).1 (step641 χ h) (by rfl)

private theorem step643 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,55), (false,41), (true,1), (true,2), (true,63), (true,68), (true,81)] :=
  resolution 72 (pair186 χ h).1 (step642 χ h) (by rfl)

private theorem step644 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,32), (false,4), (true,6), (true,33)] :=
  resolution 60 (pair198 χ h).1 (pair199 χ h).2 (by rfl)

private theorem step645 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,4), (true,5), (true,6), (true,33), (true,59)] :=
  resolution 32 (pair197 χ h).1 (step644 χ h) (by rfl)

private theorem step646 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,9), (false,4), (false,3), (true,5), (true,33), (true,59)] :=
  resolution 6 (step645 χ h) (pair14 χ h).2 (by rfl)

private theorem step647 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,9), (false,3), (true,1), (true,5), (true,7), (true,33), (true,59)] :=
  resolution 4 (pair12 χ h).1 (step646 χ h) (by rfl)

private theorem step648 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,9), (false,8), (false,3), (true,1), (true,5), (true,33), (true,59)] :=
  resolution 7 (step647 χ h) (pair11 χ h).2 (by rfl)

private theorem step649 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,8), (false,3), (true,1), (true,5), (true,33), (true,59)] :=
  resolution 9 (pair15 χ h).1 (step648 χ h) (by rfl)

private theorem step650 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,3), (true,1), (true,2), (true,5), (true,33), (true,59)] :=
  resolution 8 (pair13 χ h).1 (step649 χ h) (by rfl)

private theorem step651 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,77), (false,41), (false,3), (true,1), (true,2), (true,33), (true,59)] :=
  resolution 5 (step650 χ h) (pair245 χ h).2 (by rfl)

private theorem step652 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,77), (false,63), (false,41), (false,3), (true,1), (true,2), (true,59)] :=
  resolution 33 (step651 χ h) (pair206 χ h).2 (by rfl)

private theorem step653 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,63), (false,41), (false,3), (true,1), (true,2), (true,59), (true,68)] :=
  resolution 77 (pair181 χ h).1 (step652 χ h) (by rfl)

private theorem step654 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,63), (false,55), (false,41), (false,3), (true,1), (true,2), (true,68)] :=
  resolution 59 (step653 χ h) (pair143 χ h).2 (by rfl)

private theorem step655 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,55), (false,41), (false,3), (true,1), (true,2), (true,68), (true,81)] :=
  resolution 63 (step643 χ h) (step654 χ h) (by rfl)

private theorem step656 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,41), (false,3), (true,1), (true,2), (true,68), (true,81)] :=
  resolution 55 (pair191 χ h).1 (step655 χ h) (by rfl)

private theorem step657 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,41), (false,14), (false,3), (true,1), (true,2), (true,81)] :=
  resolution 68 (step656 χ h) (pair213 χ h).2 (by rfl)

private theorem step658 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,41), (false,3), (true,1), (true,2), (true,81)] :=
  resolution 14 (step604 χ h) (step657 χ h) (by rfl)

private theorem step659 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,41), (true,1), (true,2), (true,81)] :=
  resolution 3 (pair3 χ h).1 (step658 χ h) (by rfl)

private theorem step660 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,69), (false,41), (true,40), (true,67)] :=
  resolution 13 (pair212 χ h).1 (pair215 χ h).2 (by rfl)

private theorem step661 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,69), (false,68), (false,41), (true,40)] :=
  resolution 67 (step660 χ h) (pair151 χ h).2 (by rfl)

private theorem step662 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,68), (false,41), (true,40), (true,66), (true,72)] :=
  resolution 69 (pair158 χ h).1 (step661 χ h) (by rfl)

private theorem step663 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,75), (false,68), (false,57), (false,41), (true,40), (true,72)] :=
  resolution 66 (step662 χ h) (pair178 χ h).2 (by rfl)

private theorem step664 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,75), (false,68), (false,41), (true,1), (true,29), (true,40), (true,72)] :=
  resolution 57 (pair195 χ h).1 (step663 χ h) (by rfl)

private theorem step665 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,75), (false,68), (false,52), (false,41), (false,28), (true,1), (true,29), (true,72)] :=
  resolution 40 (step664 χ h) (pair124 χ h).2 (by rfl)

private theorem step666 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,75), (false,68), (false,41), (false,28), (true,1), (true,29), (true,53), (true,54), (true,72)] :=
  resolution 52 (pair107 χ h).1 (step665 χ h) (by rfl)

private theorem step667 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,75), (false,68), (false,50), (false,47), (false,41), (false,28), (true,1), (true,29), (true,54), (true,72)] :=
  resolution 53 (step666 χ h) (pair109 χ h).2 (by rfl)

private theorem step668 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,75), (false,68), (false,50), (false,41), (false,28), (true,1), (true,29), (true,38), (true,54), (true,72)] :=
  resolution 47 (pair113 χ h).1 (step667 χ h) (by rfl)

private theorem step669 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,75), (false,68), (false,50), (false,41), (false,30), (false,28), (true,1), (true,38), (true,54), (true,72)] :=
  resolution 29 (step668 χ h) (pair67 χ h).2 (by rfl)

private theorem step670 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,75), (false,68), (false,50), (false,41), (false,28), (true,1), (true,38), (true,42), (true,54), (true,72)] :=
  resolution 30 (pair126 χ h).1 (step669 χ h) (by rfl)

private theorem step671 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,79), (false,76), (true,77), (true,81)] :=
  resolution 73 (pair175 χ h).1 (pair172 χ h).2 (by rfl)

private theorem step672 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,79), (true,77), (true,78), (true,81)] :=
  resolution 76 (pair167 χ h).1 (step671 χ h) (by rfl)

private theorem step673 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,79), (false,68), (false,59), (true,78), (true,81)] :=
  resolution 77 (step672 χ h) (pair181 χ h).2 (by rfl)

private theorem step674 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,79), (false,68), (true,5), (true,32), (true,78), (true,81)] :=
  resolution 59 (pair197 χ h).1 (step673 χ h) (by rfl)

private theorem step675 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,45), (false,41), (true,40), (true,43)] :=
  resolution 37 (pair92 χ h).1 (pair95 χ h).2 (by rfl)

private theorem step676 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,45), (false,44), (false,41), (true,40)] :=
  resolution 43 (step675 χ h) (pair91 χ h).2 (by rfl)

private theorem step677 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,44), (false,41), (true,36), (true,40), (true,54)] :=
  resolution 45 (pair122 χ h).1 (step676 χ h) (by rfl)

private theorem step678 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,63), (false,44), (false,41), (false,9), (true,40), (true,54)] :=
  resolution 36 (step677 χ h) (pair202 χ h).2 (by rfl)

private theorem step679 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,63), (false,44), (false,41), (true,7), (true,8), (true,40), (true,54)] :=
  resolution 9 (pair11 χ h).1 (step678 χ h) (by rfl)

private theorem step680 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,63), (false,44), (false,41), (false,5), (false,2), (true,7), (true,40), (true,54)] :=
  resolution 8 (step679 χ h) (pair13 χ h).2 (by rfl)

private theorem step681 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,79), (false,68), (false,63), (false,44), (false,41), (false,2), (true,7), (true,32), (true,40), (true,54), (true,78), (true,81)] :=
  resolution 5 (step674 χ h) (step680 χ h) (by rfl)

private theorem step682 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,79), (false,68), (false,63), (false,44), (false,42), (false,41), (false,2), (true,7), (true,32), (true,54), (true,78), (true,81)] :=
  resolution 40 (step681 χ h) (pair87 χ h).2 (by rfl)

private theorem step683 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,79), (false,75), (false,68), (false,63), (false,50), (false,44), (false,41), (false,28), (false,2), (true,1), (true,7), (true,32), (true,38), (true,54), (true,72), (true,78), (true,81)] :=
  resolution 42 (step670 χ h) (step682 χ h) (by rfl)

private theorem step684 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,79), (false,75), (false,68), (false,63), (false,50), (false,44), (false,41), (false,28), (false,2), (true,1), (true,7), (true,32), (true,38), (true,72), (true,78), (true,81)] :=
  resolution 54 (step683 χ h) (pair127 χ h).2 (by rfl)

private theorem step685 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,79), (false,75), (false,68), (false,63), (false,50), (false,44), (false,41), (false,2), (true,1), (true,7), (true,32), (true,38), (true,55), (true,72), (true,78), (true,81)] :=
  resolution 28 (pair192 χ h).1 (step684 χ h) (by rfl)

private theorem step686 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,79), (false,75), (false,63), (false,50), (false,44), (false,41), (false,2), (true,1), (true,7), (true,32), (true,38), (true,55), (true,72), (true,78), (true,81)] :=
  resolution 68 (pair191 χ h).1 (step685 χ h) (by rfl)

private theorem step687 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,53), (false,41), (true,38), (true,47)] :=
  resolution 29 (pair113 χ h).1 (pair125 χ h).2 (by rfl)

private theorem step688 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,53), (false,50), (false,41), (true,38)] :=
  resolution 47 (step687 χ h) (pair109 χ h).2 (by rfl)

private theorem step689 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,50), (false,41), (true,38), (true,52), (true,54)] :=
  resolution 53 (pair107 χ h).1 (step688 χ h) (by rfl)

private theorem step690 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,50), (false,41), (false,40), (false,28), (true,38), (true,54)] :=
  resolution 52 (step689 χ h) (pair124 χ h).2 (by rfl)

private theorem step691 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,50), (false,41), (false,28), (true,37), (true,38), (true,43), (true,54)] :=
  resolution 40 (pair92 χ h).1 (step690 χ h) (by rfl)

private theorem step692 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,50), (false,45), (false,41), (false,28), (true,38), (true,43), (true,54)] :=
  resolution 37 (step691 χ h) (pair95 χ h).2 (by rfl)

private theorem step693 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,50), (false,45), (false,44), (false,41), (false,28), (true,38), (true,54)] :=
  resolution 43 (step692 χ h) (pair91 χ h).2 (by rfl)

private theorem step694 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,50), (false,44), (false,41), (false,28), (true,36), (true,38), (true,54)] :=
  resolution 45 (pair122 χ h).1 (step693 χ h) (by rfl)

private theorem step695 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,50), (false,44), (false,41), (false,28), (true,36), (true,38)] :=
  resolution 54 (step694 χ h) (pair127 χ h).2 (by rfl)

private theorem step696 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,50), (false,44), (false,41), (true,32), (true,36), (true,38)] :=
  resolution 28 (pair79 χ h).1 (step695 χ h) (by rfl)

private theorem step697 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,63), (false,50), (false,44), (false,41), (false,9), (true,32), (true,38)] :=
  resolution 36 (step696 χ h) (pair202 χ h).2 (by rfl)

private theorem step698 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,63), (false,50), (false,44), (false,41), (true,7), (true,8), (true,32), (true,38)] :=
  resolution 9 (pair11 χ h).1 (step697 χ h) (by rfl)

private theorem step699 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,63), (false,50), (false,44), (false,41), (false,5), (false,2), (true,7), (true,32), (true,38)] :=
  resolution 8 (step698 χ h) (pair13 χ h).2 (by rfl)

private theorem step700 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,63), (false,50), (false,44), (false,41), (false,2), (true,7), (true,32), (true,38), (true,59)] :=
  resolution 5 (pair197 χ h).1 (step699 χ h) (by rfl)

private theorem step701 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,63), (false,55), (false,50), (false,44), (false,41), (false,2), (true,7), (true,32), (true,38)] :=
  resolution 59 (step700 χ h) (pair143 χ h).2 (by rfl)

private theorem step702 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,79), (false,75), (false,63), (false,50), (false,44), (false,41), (false,2), (true,1), (true,7), (true,32), (true,38), (true,72), (true,78), (true,81)] :=
  resolution 55 (step686 χ h) (step701 χ h) (by rfl)

private theorem step703 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,79), (false,75), (false,63), (false,50), (false,44), (false,41), (false,2), (true,1), (true,7), (true,38), (true,72), (true,78), (true,81)] :=
  resolution 32 (step702 χ h) (pair117 χ h).2 (by rfl)

private theorem step704 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,79), (false,75), (false,63), (false,44), (false,41), (false,2), (true,1), (true,7), (true,19), (true,38), (true,72), (true,78), (true,81)] :=
  resolution 50 (pair239 χ h).1 (step703 χ h) (by rfl)

private theorem step705 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,79), (false,75), (false,44), (false,41), (false,2), (true,1), (true,7), (true,19), (true,38), (true,72), (true,78), (true,81)] :=
  resolution 63 (pair186 χ h).1 (step704 χ h) (by rfl)

private theorem step706 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,79), (false,75), (false,44), (false,41), (false,10), (false,2), (true,1), (true,7), (true,19), (true,38), (true,78), (true,81)] :=
  resolution 72 (step705 χ h) (pair223 χ h).2 (by rfl)

private theorem step707 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,79), (false,75), (false,44), (false,41), (false,2), (true,1), (true,7), (true,19), (true,38), (true,78), (true,81)] :=
  resolution 10 (pair48 χ h).1 (step706 χ h) (by rfl)

private theorem step708 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,20), (false,2), (true,1), (true,21)] :=
  resolution 11 (pair51 χ h).1 (pair49 χ h).2 (by rfl)

private theorem step709 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,20), (false,19), (false,2), (true,1)] :=
  resolution 21 (step708 χ h) (pair35 χ h).2 (by rfl)

private theorem step710 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,19), (false,2), (true,1), (true,23), (true,26)] :=
  resolution 20 (pair45 χ h).1 (step709 χ h) (by rfl)

private theorem step711 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,27), (false,25), (false,19), (false,2), (true,1), (true,23)] :=
  resolution 26 (step710 χ h) (pair43 χ h).2 (by rfl)

private theorem step712 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,27), (false,19), (false,2), (true,1), (true,13), (true,23)] :=
  resolution 25 (pair60 χ h).1 (step711 χ h) (by rfl)

private theorem step713 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,27), (false,19), (false,16), (false,10), (false,2), (true,1), (true,23)] :=
  resolution 13 (step712 χ h) (pair28 χ h).2 (by rfl)

private theorem step714 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,27), (false,19), (false,10), (false,2), (true,1), (true,23), (true,43), (true,70)] :=
  resolution 16 (pair216 χ h).1 (step713 χ h) (by rfl)

private theorem step715 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,40), (false,27), (false,19), (false,10), (false,2), (true,1), (true,23), (true,43)] :=
  resolution 70 (step714 χ h) (pair220 χ h).2 (by rfl)

private theorem step716 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,27), (false,19), (false,10), (false,2), (true,1), (true,23), (true,37), (true,43)] :=
  resolution 40 (pair92 χ h).1 (step715 χ h) (by rfl)

private theorem step717 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,45), (false,41), (false,27), (false,19), (false,10), (false,2), (true,1), (true,23), (true,43)] :=
  resolution 37 (step716 χ h) (pair95 χ h).2 (by rfl)

private theorem step718 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,45), (false,44), (false,41), (false,27), (false,19), (false,10), (false,2), (true,1), (true,23)] :=
  resolution 43 (step717 χ h) (pair91 χ h).2 (by rfl)

private theorem step719 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,44), (false,41), (false,27), (false,19), (false,10), (false,2), (true,1), (true,18), (true,23), (true,72)] :=
  resolution 45 (pair218 χ h).1 (step718 χ h) (by rfl)

private theorem step720 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,44), (false,41), (false,27), (false,19), (false,10), (false,2), (true,1), (true,18), (true,23)] :=
  resolution 72 (step719 χ h) (pair223 χ h).2 (by rfl)

private theorem step721 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,44), (false,41), (false,27), (false,19), (false,2), (true,1), (true,14), (true,18), (true,23)] :=
  resolution 10 (pair31 χ h).1 (step720 χ h) (by rfl)

private theorem step722 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,44), (false,41), (false,27), (false,19), (false,9), (false,2), (true,1), (true,14), (true,23)] :=
  resolution 18 (step721 χ h) (pair58 χ h).2 (by rfl)

private theorem step723 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,44), (false,41), (false,27), (false,19), (false,2), (true,1), (true,7), (true,8), (true,14), (true,23)] :=
  resolution 9 (pair11 χ h).1 (step722 χ h) (by rfl)

private theorem step724 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,44), (false,41), (false,27), (false,19), (false,5), (false,2), (true,1), (true,7), (true,14), (true,23)] :=
  resolution 8 (step723 χ h) (pair13 χ h).2 (by rfl)

private theorem step725 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,44), (false,41), (false,27), (false,19), (false,2), (true,1), (true,7), (true,14), (true,23)] :=
  resolution 5 (pair53 χ h).1 (step724 χ h) (by rfl)

private theorem step726 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,44), (false,41), (false,27), (false,19), (false,2), (true,1), (true,7), (true,14)] :=
  resolution 23 (step725 χ h) (pair47 χ h).2 (by rfl)

private theorem step727 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,79), (false,75), (false,44), (false,41), (false,27), (false,2), (true,1), (true,7), (true,14), (true,38), (true,78), (true,81)] :=
  resolution 19 (step707 χ h) (step726 χ h) (by rfl)

private theorem step728 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,79), (false,75), (false,44), (false,41), (false,2), (true,1), (true,7), (true,14), (true,38), (true,78), (true,81)] :=
  resolution 27 (pair63 χ h).1 (step727 χ h) (by rfl)

private theorem step729 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,56), (false,55), (false,2), (true,1)] :=
  resolution 57 (step469 χ h) (pair131 χ h).2 (by rfl)

private theorem step730 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,56), (false,2), (true,1), (true,68), (true,81)] :=
  resolution 55 (pair191 χ h).1 (step729 χ h) (by rfl)

private theorem step731 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,2), (true,1), (true,68), (true,80), (true,81)] :=
  resolution 56 (pair189 χ h).1 (step730 χ h) (by rfl)

private theorem step732 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,41), (false,14), (false,2), (true,1), (true,80), (true,81)] :=
  resolution 68 (step731 χ h) (pair213 χ h).2 (by rfl)

private theorem step733 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,79), (false,75), (false,44), (false,41), (false,2), (true,1), (true,7), (true,38), (true,78), (true,80), (true,81)] :=
  resolution 14 (step728 χ h) (step732 χ h) (by rfl)

private theorem step734 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,79), (false,75), (false,44), (false,41), (false,2), (true,1), (true,7), (true,78), (true,80), (true,81)] :=
  resolution 38 (step733 χ h) (pair93 χ h).2 (by rfl)

private theorem step735 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,79), (false,75), (false,41), (false,2), (true,1), (true,7), (true,78), (true,80), (true,81)] :=
  resolution 44 (pair251 χ h).1 (step734 χ h) (by rfl)

private theorem step736 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,79), (false,41), (false,2), (true,1), (true,7), (true,78), (true,80), (true,81)] :=
  resolution 75 (pair174 χ h).1 (step735 χ h) (by rfl)

private theorem step737 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,79), (false,41), (false,4), (false,2), (true,1), (true,7), (true,80), (true,81)] :=
  resolution 78 (step736 χ h) (pair247 χ h).2 (by rfl)

private theorem step738 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,79), (false,41), (false,2), (true,1), (true,7), (true,80), (true,81)] :=
  resolution 4 (pair12 χ h).1 (step737 χ h) (by rfl)

private theorem step739 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,62), (false,2), (true,1), (true,63)] :=
  resolution 32 (pair207 χ h).1 (pair205 χ h).2 (by rfl)

private theorem step740 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,62), (false,61), (false,2), (true,1)] :=
  resolution 63 (step739 χ h) (pair139 χ h).2 (by rfl)

private theorem step741 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,62), (false,2), (true,1), (true,71), (true,81)] :=
  resolution 61 (pair187 χ h).1 (step740 χ h) (by rfl)

private theorem step742 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,2), (true,1), (true,71), (true,80), (true,81)] :=
  resolution 62 (pair185 χ h).1 (step741 χ h) (by rfl)

private theorem step743 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,41), (false,11), (false,2), (true,1), (true,80), (true,81)] :=
  resolution 71 (step742 χ h) (pair221 χ h).2 (by rfl)

private theorem step744 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,41), (false,2), (true,1), (true,14), (true,17), (true,80), (true,81)] :=
  resolution 11 (pair29 χ h).1 (step743 χ h) (by rfl)

private theorem step745 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,41), (false,27), (false,7), (false,2), (true,1), (true,14), (true,80), (true,81)] :=
  resolution 17 (step744 χ h) (pair59 χ h).2 (by rfl)

private theorem step746 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,41), (false,7), (false,2), (true,1), (true,14), (true,80), (true,81)] :=
  resolution 27 (pair63 χ h).1 (step745 χ h) (by rfl)

private theorem step747 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,41), (false,7), (false,2), (true,1), (true,80), (true,81)] :=
  resolution 14 (step746 χ h) (step732 χ h) (by rfl)

private theorem step748 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,79), (false,41), (false,2), (true,1), (true,80), (true,81)] :=
  resolution 7 (step738 χ h) (step747 χ h) (by rfl)

private theorem step749 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,41), (false,2), (true,1), (true,80), (true,81)] :=
  resolution 79 (pair171 χ h).1 (step748 χ h) (by rfl)

private theorem step750 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,41), (false,2), (true,1), (true,81)] :=
  resolution 80 (step749 χ h) (pair253 χ h).2 (by rfl)

private theorem step751 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,41), (true,1), (true,81)] :=
  resolution 2 (step659 χ h) (step750 χ h) (by rfl)

private theorem step752 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,41), (false,13), (true,15), (true,42)] :=
  resolution 69 (pair214 χ h).1 (pair215 χ h).2 (by rfl)

private theorem step753 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,41), (false,27), (false,13), (false,3), (true,42)] :=
  resolution 15 (step752 χ h) (pair62 χ h).2 (by rfl)

private theorem step754 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,41), (false,27), (false,3), (true,1), (true,25), (true,42)] :=
  resolution 13 (pair60 χ h).1 (step753 χ h) (by rfl)

private theorem step755 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,41), (false,27), (false,26), (false,3), (true,1), (true,42)] :=
  resolution 25 (step754 χ h) (pair43 χ h).2 (by rfl)

private theorem step756 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,41), (false,26), (false,3), (true,1), (true,14), (true,42)] :=
  resolution 27 (pair63 χ h).1 (step755 χ h) (by rfl)

private theorem step757 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,41), (false,3), (true,1), (true,2), (true,14), (true,42)] :=
  resolution 26 (pair61 χ h).1 (step756 χ h) (by rfl)

private theorem step758 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,30), (false,28), (true,1), (true,57)] :=
  resolution 29 (pair195 χ h).1 (pair67 χ h).2 (by rfl)

private theorem step759 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,28), (true,1), (true,42), (true,54), (true,57)] :=
  resolution 30 (pair126 χ h).1 (step758 χ h) (by rfl)

private theorem step760 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,41), (false,28), (true,1), (true,42), (true,57)] :=
  resolution 54 (step759 χ h) (pair127 χ h).2 (by rfl)

private theorem step761 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,41), (true,1), (true,42), (true,55), (true,57)] :=
  resolution 28 (pair192 χ h).1 (step760 χ h) (by rfl)

private theorem step762 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,75), (false,65), (false,41), (true,1), (true,42), (true,57)] :=
  resolution 55 (step761 χ h) (pair179 χ h).2 (by rfl)

private theorem step763 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,65), (false,41), (true,1), (true,42), (true,57), (true,66)] :=
  resolution 75 (pair178 χ h).1 (step762 χ h) (by rfl)

private theorem step764 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,81), (false,69), (false,65), (false,41), (true,1), (true,42), (true,66)] :=
  resolution 57 (step763 χ h) (pair190 χ h).2 (by rfl)

private theorem step765 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,81), (false,69), (false,65), (false,64), (false,41), (true,1), (true,42)] :=
  resolution 66 (step764 χ h) (pair147 χ h).2 (by rfl)

private theorem step766 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,81), (false,69), (false,64), (false,41), (true,1), (true,42), (true,68), (true,71)] :=
  resolution 65 (pair157 χ h).1 (step765 χ h) (by rfl)

private theorem step767 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,81), (false,64), (false,41), (true,1), (true,42), (true,67), (true,68), (true,71)] :=
  resolution 69 (pair151 χ h).1 (step766 χ h) (by rfl)

private theorem step768 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,81), (false,70), (false,64), (false,41), (true,1), (true,42), (true,68), (true,71)] :=
  resolution 67 (step767 χ h) (pair156 χ h).2 (by rfl)

private theorem step769 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,81), (false,64), (false,41), (true,1), (true,42), (true,68), (true,71), (true,72)] :=
  resolution 70 (pair155 χ h).1 (step768 χ h) (by rfl)

private theorem step770 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,81), (false,64), (false,41), (false,11), (true,1), (true,42), (true,68), (true,72)] :=
  resolution 71 (step769 χ h) (pair221 χ h).2 (by rfl)

private theorem step771 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,81), (false,64), (false,41), (true,1), (true,21), (true,42), (true,68), (true,72)] :=
  resolution 11 (pair51 χ h).1 (step770 χ h) (by rfl)

private theorem step772 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,81), (false,64), (false,41), (false,12), (false,3), (true,1), (true,42), (true,68), (true,72)] :=
  resolution 21 (step771 χ h) (pair50 χ h).2 (by rfl)

private theorem step773 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,81), (false,64), (false,41), (false,3), (true,1), (true,42), (true,68), (true,72)] :=
  resolution 12 (pair222 χ h).1 (step772 χ h) (by rfl)

private theorem step774 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,81), (false,41), (false,3), (true,1), (true,42), (true,68), (true,72)] :=
  resolution 64 (pair159 χ h).1 (step773 χ h) (by rfl)

private theorem step775 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,41), (false,31), (true,33), (true,42)] :=
  resolution 51 (pair118 χ h).1 (pair119 χ h).2 (by rfl)

private theorem step776 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,41), (false,32), (false,31), (true,42)] :=
  resolution 33 (step775 χ h) (pair71 χ h).2 (by rfl)

private theorem step777 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,41), (false,32), (true,1), (true,42), (true,61)] :=
  resolution 31 (pair204 χ h).1 (step776 χ h) (by rfl)

private theorem step778 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,58), (false,55), (false,41), (false,32), (true,1), (true,42)] :=
  resolution 61 (step777 χ h) (pair140 χ h).2 (by rfl)

private theorem step779 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,58), (false,41), (false,32), (true,1), (true,42), (true,59), (true,63)] :=
  resolution 55 (pair143 χ h).1 (step778 χ h) (by rfl)

private theorem step780 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,60), (false,58), (false,41), (false,32), (true,1), (true,42), (true,63)] :=
  resolution 59 (step779 χ h) (pair135 χ h).2 (by rfl)

private theorem step781 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,58), (false,41), (false,32), (true,1), (true,42), (true,57), (true,63)] :=
  resolution 60 (pair142 χ h).1 (step780 χ h) (by rfl)

private theorem step782 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,81), (false,69), (false,58), (false,41), (false,32), (true,1), (true,42), (true,63)] :=
  resolution 57 (step781 χ h) (pair190 χ h).2 (by rfl)

private theorem step783 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,81), (false,58), (false,41), (false,32), (true,1), (true,15), (true,42), (true,63)] :=
  resolution 69 (pair214 χ h).1 (step782 χ h) (by rfl)

private theorem step784 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,81), (false,58), (false,41), (false,32), (false,14), (false,13), (true,1), (true,42), (true,63)] :=
  resolution 15 (step783 χ h) (pair23 χ h).2 (by rfl)

private theorem step785 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,81), (false,58), (false,41), (false,32), (false,14), (true,1), (true,25), (true,42), (true,63)] :=
  resolution 13 (pair60 χ h).1 (step784 χ h) (by rfl)

private theorem step786 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,81), (false,58), (false,41), (false,32), (false,22), (false,19), (false,14), (true,1), (true,42), (true,63)] :=
  resolution 25 (step785 χ h) (pair44 χ h).2 (by rfl)

private theorem step787 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,81), (false,58), (false,41), (false,32), (false,19), (false,14), (true,1), (true,42), (true,50), (true,63), (true,78)] :=
  resolution 22 (pair231 χ h).1 (step786 χ h) (by rfl)

private theorem step788 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,81), (false,41), (false,32), (false,19), (false,14), (true,1), (true,42), (true,50), (true,63), (true,68), (true,78)] :=
  resolution 58 (pair183 χ h).1 (step787 χ h) (by rfl)

private theorem step789 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,41), (false,38), (true,1), (true,50), (true,57)] :=
  resolution 29 (pair195 χ h).1 (step620 χ h) (by rfl)

private theorem step790 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,41), (false,38), (false,30), (false,3), (true,1), (true,50)] :=
  resolution 57 (step789 χ h) (pair194 χ h).2 (by rfl)

private theorem step791 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,41), (false,38), (false,3), (true,1), (true,42), (true,50), (true,54)] :=
  resolution 30 (pair126 χ h).1 (step790 χ h) (by rfl)

private theorem step792 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,57), (false,55), (true,68), (true,80)] :=
  resolution 56 (pair189 χ h).1 (pair131 χ h).2 (by rfl)

private theorem step793 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,55), (true,66), (true,68), (true,75), (true,80)] :=
  resolution 57 (pair178 χ h).1 (step792 χ h) (by rfl)

private theorem step794 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,72), (false,69), (false,55), (true,68), (true,75), (true,80)] :=
  resolution 66 (step793 χ h) (pair158 χ h).2 (by rfl)

private theorem step795 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,72), (false,55), (true,67), (true,68), (true,75), (true,80)] :=
  resolution 69 (pair151 χ h).1 (step794 χ h) (by rfl)

private theorem step796 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,79), (false,72), (false,55), (true,68), (true,75), (true,80)] :=
  resolution 67 (step795 χ h) (pair188 χ h).2 (by rfl)

private theorem step797 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,81), (false,79), (false,72), (false,55), (true,68), (true,75)] :=
  resolution 80 (step796 χ h) (pair171 χ h).2 (by rfl)

private theorem step798 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,81), (false,78), (false,72), (false,55), (false,32), (false,7), (true,1), (true,2), (true,68), (true,75)] :=
  resolution 79 (step362 χ h) (step797 χ h) (by rfl)

private theorem step799 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,81), (false,78), (false,72), (false,32), (false,7), (true,1), (true,2), (true,28), (true,68), (true,75)] :=
  resolution 55 (pair192 χ h).1 (step798 χ h) (by rfl)

private theorem step800 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,81), (false,78), (false,72), (false,54), (false,41), (false,32), (false,7), (true,1), (true,2), (true,68), (true,75)] :=
  resolution 28 (step799 χ h) (pair127 χ h).2 (by rfl)

private theorem step801 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,81), (false,78), (false,72), (false,41), (false,38), (false,32), (false,7), (false,3), (true,1), (true,2), (true,42), (true,50), (true,68), (true,75)] :=
  resolution 54 (step791 χ h) (step800 χ h) (by rfl)

private theorem step802 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,81), (false,78), (false,72), (false,41), (false,38), (false,32), (false,3), (true,1), (true,2), (true,4), (true,42), (true,50), (true,68), (true,75)] :=
  resolution 7 (pair12 χ h).1 (step801 χ h) (by rfl)

private theorem step803 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,81), (false,78), (false,72), (false,41), (false,38), (false,32), (false,3), (true,1), (true,2), (true,42), (true,50), (true,68), (true,75)] :=
  resolution 4 (step802 χ h) (pair247 χ h).2 (by rfl)

private theorem step804 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,81), (false,78), (false,72), (false,41), (false,32), (false,3), (true,1), (true,2), (true,42), (true,50), (true,68), (true,75)] :=
  resolution 38 (pair243 χ h).1 (step803 χ h) (by rfl)

private theorem step805 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,81), (false,78), (false,72), (false,41), (false,32), (false,3), (true,1), (true,2), (true,42), (true,50), (true,68)] :=
  resolution 75 (step804 χ h) (pair174 χ h).2 (by rfl)

private theorem step806 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,81), (false,72), (false,41), (false,32), (false,19), (false,14), (false,3), (true,1), (true,2), (true,42), (true,50), (true,63), (true,68)] :=
  resolution 78 (step788 χ h) (step805 χ h) (by rfl)

private theorem step807 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,81), (false,72), (false,41), (false,32), (false,14), (false,3), (true,1), (true,2), (true,10), (true,42), (true,50), (true,63), (true,68)] :=
  resolution 19 (pair48 χ h).1 (step806 χ h) (by rfl)

private theorem step808 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,81), (false,72), (false,41), (false,32), (false,14), (false,3), (true,1), (true,2), (true,42), (true,50), (true,63), (true,68)] :=
  resolution 10 (step807 χ h) (pair223 χ h).2 (by rfl)

private theorem step809 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,81), (false,72), (false,41), (false,32), (false,14), (false,3), (true,1), (true,2), (true,42), (true,63), (true,68)] :=
  resolution 50 (step808 χ h) (pair117 χ h).2 (by rfl)

private theorem step810 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,81), (false,72), (false,41), (false,14), (false,3), (true,1), (true,2), (true,42), (true,63), (true,68)] :=
  resolution 32 (pair207 χ h).1 (step809 χ h) (by rfl)

private theorem step811 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,81), (false,72), (false,41), (false,14), (false,3), (true,1), (true,2), (true,42), (true,68)] :=
  resolution 63 (step810 χ h) (pair186 χ h).2 (by rfl)

private theorem step812 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,81), (false,41), (false,14), (false,3), (true,1), (true,2), (true,42), (true,68)] :=
  resolution 72 (step774 χ h) (step811 χ h) (by rfl)

private theorem step813 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,81), (false,41), (false,14), (false,3), (true,1), (true,2), (true,42)] :=
  resolution 68 (step812 χ h) (pair213 χ h).2 (by rfl)

private theorem step814 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,81), (false,41), (false,3), (true,1), (true,2), (true,42)] :=
  resolution 14 (step757 χ h) (step813 χ h) (by rfl)

private theorem step815 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,81), (false,41), (false,3), (true,1), (true,2)] :=
  resolution 42 (step814 χ h) (pair254 χ h).2 (by rfl)

private theorem step816 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,81), (false,41), (true,1), (true,2)] :=
  resolution 3 (pair3 χ h).1 (step815 χ h) (by rfl)

private theorem step817 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,62), (false,8), (true,7), (true,63)] :=
  resolution 35 (pair203 χ h).1 (pair201 χ h).2 (by rfl)

private theorem step818 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,62), (false,61), (false,8), (true,7)] :=
  resolution 63 (step817 χ h) (pair139 χ h).2 (by rfl)

private theorem step819 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,61), (false,8), (true,7), (true,71), (true,80)] :=
  resolution 62 (pair185 χ h).1 (step818 χ h) (by rfl)

private theorem step820 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,81), (false,61), (false,8), (true,7), (true,80)] :=
  resolution 71 (step819 χ h) (pair187 χ h).2 (by rfl)

private theorem step821 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,81), (false,8), (true,1), (true,7), (true,31), (true,80)] :=
  resolution 61 (pair204 χ h).1 (step820 χ h) (by rfl)

private theorem step822 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,81), (false,34), (false,28), (false,8), (true,1), (true,7), (true,80)] :=
  resolution 31 (step821 χ h) (pair76 χ h).2 (by rfl)

private theorem step823 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,81), (false,34), (false,8), (true,1), (true,7), (true,38), (true,48), (true,80)] :=
  resolution 28 (pair115 χ h).1 (step822 χ h) (by rfl)

private theorem step824 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,81), (false,47), (false,46), (false,34), (false,8), (true,1), (true,7), (true,38), (true,80)] :=
  resolution 48 (step823 χ h) (pair99 χ h).2 (by rfl)

private theorem step825 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,81), (false,47), (false,34), (false,8), (true,1), (true,7), (true,38), (true,50), (true,54), (true,80)] :=
  resolution 46 (pair111 χ h).1 (step824 χ h) (by rfl)

private theorem step826 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,81), (false,53), (false,47), (false,34), (false,8), (true,1), (true,7), (true,38), (true,54), (true,80)] :=
  resolution 50 (step825 χ h) (pair109 χ h).2 (by rfl)

private theorem step827 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,81), (false,53), (false,34), (false,8), (true,1), (true,7), (true,29), (true,38), (true,54), (true,80)] :=
  resolution 47 (pair113 χ h).1 (step826 χ h) (by rfl)

private theorem step828 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,81), (false,66), (false,53), (false,34), (false,10), (false,8), (true,1), (true,7), (true,29), (true,54), (true,80)] :=
  resolution 38 (step827 χ h) (pair211 χ h).2 (by rfl)

private theorem step829 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,81), (false,53), (false,34), (false,10), (false,8), (true,1), (true,7), (true,29), (true,54), (true,69), (true,72), (true,80)] :=
  resolution 66 (pair158 χ h).1 (step828 χ h) (by rfl)

private theorem step830 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,81), (false,57), (false,53), (false,34), (false,10), (false,8), (true,1), (true,7), (true,29), (true,54), (true,72), (true,80)] :=
  resolution 69 (step829 χ h) (pair190 χ h).2 (by rfl)

private theorem step831 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,81), (false,53), (false,34), (false,10), (false,8), (true,1), (true,7), (true,29), (true,54), (true,72), (true,80)] :=
  resolution 57 (pair195 χ h).1 (step830 χ h) (by rfl)

private theorem step832 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,81), (false,53), (false,41), (false,34), (false,10), (false,8), (true,1), (true,7), (true,54), (true,72), (true,80)] :=
  resolution 29 (step831 χ h) (pair125 χ h).2 (by rfl)

private theorem step833 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,81), (false,41), (false,34), (false,10), (false,8), (true,1), (true,7), (true,26), (true,54), (true,72), (true,80)] :=
  resolution 53 (pair233 χ h).1 (step832 χ h) (by rfl)

private theorem step834 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,81), (false,41), (false,34), (false,27), (false,25), (false,10), (false,8), (true,1), (true,7), (true,54), (true,72), (true,80)] :=
  resolution 26 (step833 χ h) (pair43 χ h).2 (by rfl)

private theorem step835 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,81), (false,41), (false,34), (false,27), (false,10), (false,8), (true,1), (true,7), (true,13), (true,54), (true,72), (true,80)] :=
  resolution 25 (pair60 χ h).1 (step834 χ h) (by rfl)

private theorem step836 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,81), (false,41), (false,34), (false,27), (false,16), (false,10), (false,8), (true,1), (true,7), (true,54), (true,72), (true,80)] :=
  resolution 13 (step835 χ h) (pair28 χ h).2 (by rfl)

private theorem step837 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,81), (false,41), (false,34), (false,27), (false,10), (false,8), (true,1), (true,7), (true,44), (true,54), (true,72), (true,80)] :=
  resolution 16 (pair219 χ h).1 (step836 χ h) (by rfl)

private theorem step838 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,81), (false,41), (false,34), (false,27), (false,10), (false,8), (true,1), (true,7), (true,44), (true,54), (true,80)] :=
  resolution 72 (step837 χ h) (pair223 χ h).2 (by rfl)

private theorem step839 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,81), (false,41), (false,34), (false,27), (false,8), (true,1), (true,7), (true,19), (true,44), (true,54), (true,80)] :=
  resolution 10 (pair48 χ h).1 (step838 χ h) (by rfl)

private theorem step840 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,81), (false,41), (false,34), (false,27), (false,23), (false,8), (true,1), (true,7), (true,44), (true,54), (true,80)] :=
  resolution 19 (step839 χ h) (pair47 χ h).2 (by rfl)

private theorem step841 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,81), (false,41), (false,34), (false,27), (false,8), (true,1), (true,5), (true,7), (true,14), (true,44), (true,54), (true,80)] :=
  resolution 23 (pair53 χ h).1 (step840 χ h) (by rfl)

private theorem step842 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,81), (false,41), (false,34), (false,27), (false,9), (false,8), (true,1), (true,5), (true,14), (true,44), (true,54), (true,80)] :=
  resolution 7 (step841 χ h) (pair11 χ h).2 (by rfl)

private theorem step843 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,81), (false,41), (false,34), (false,27), (false,8), (true,1), (true,5), (true,14), (true,44), (true,54), (true,80)] :=
  resolution 9 (pair15 χ h).1 (step842 χ h) (by rfl)

private theorem step844 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,81), (false,41), (false,34), (false,27), (false,8), (false,2), (true,1), (true,14), (true,44), (true,54), (true,80)] :=
  resolution 5 (step843 χ h) (pair13 χ h).2 (by rfl)

private theorem step845 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,81), (false,41), (false,34), (false,27), (false,2), (true,1), (true,14), (true,44), (true,54), (true,80)] :=
  resolution 8 (pair249 χ h).1 (step844 χ h) (by rfl)

private theorem step846 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,81), (false,41), (false,27), (false,2), (true,1), (true,14), (true,44), (true,54), (true,80)] :=
  resolution 34 (pair123 χ h).1 (step845 χ h) (by rfl)

private theorem step847 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,81), (false,75), (false,53), (false,41), (true,1), (true,72)] :=
  resolution 29 (step479 χ h) (pair125 χ h).2 (by rfl)

private theorem step848 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,81), (false,75), (false,41), (true,1), (true,26), (true,72), (true,80)] :=
  resolution 53 (pair233 χ h).1 (step847 χ h) (by rfl)

private theorem step849 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,81), (false,75), (false,41), (false,10), (true,1), (true,26), (true,80)] :=
  resolution 72 (step848 χ h) (pair223 χ h).2 (by rfl)

private theorem step850 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,81), (false,75), (false,41), (true,1), (true,19), (true,26), (true,80)] :=
  resolution 10 (pair48 χ h).1 (step849 χ h) (by rfl)

private theorem step851 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,81), (false,75), (false,41), (false,25), (false,22), (true,1), (true,26), (true,80)] :=
  resolution 19 (step850 χ h) (pair44 χ h).2 (by rfl)

private theorem step852 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,81), (false,75), (false,41), (false,27), (false,25), (false,22), (true,1), (true,80)] :=
  resolution 26 (step851 χ h) (pair43 χ h).2 (by rfl)

private theorem step853 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,81), (false,75), (false,41), (false,27), (false,22), (true,1), (true,13), (true,80)] :=
  resolution 25 (pair60 χ h).1 (step852 χ h) (by rfl)

private theorem step854 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,81), (false,75), (false,41), (false,27), (false,22), (false,4), (true,1), (true,80)] :=
  resolution 13 (step853 χ h) (pair52 χ h).2 (by rfl)

private theorem step855 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,81), (false,75), (false,41), (false,27), (false,4), (true,1), (true,50), (true,78), (true,80)] :=
  resolution 22 (pair231 χ h).1 (step854 χ h) (by rfl)

private theorem step856 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,81), (false,75), (false,30), (false,28), (true,1), (true,72)] :=
  resolution 29 (step479 χ h) (pair67 χ h).2 (by rfl)

private theorem step857 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,81), (false,75), (false,30), (true,1), (true,55), (true,72)] :=
  resolution 28 (pair192 χ h).1 (step856 χ h) (by rfl)

private theorem step858 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,81), (false,75), (false,65), (false,30), (true,1), (true,72)] :=
  resolution 55 (step857 χ h) (pair179 χ h).2 (by rfl)

private theorem step859 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,81), (false,75), (false,30), (true,1), (true,11), (true,38), (true,72)] :=
  resolution 65 (pair209 χ h).1 (step858 χ h) (by rfl)

private theorem step860 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,81), (false,75), (false,30), (false,12), (false,10), (true,1), (true,38), (true,72)] :=
  resolution 11 (step859 χ h) (pair19 χ h).2 (by rfl)

private theorem step861 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,81), (false,75), (false,30), (false,10), (true,1), (true,38), (true,42), (true,72)] :=
  resolution 12 (pair222 χ h).1 (step860 χ h) (by rfl)

private theorem step862 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,81), (false,75), (false,10), (true,1), (true,38), (true,42), (true,54), (true,72)] :=
  resolution 30 (pair126 χ h).1 (step861 χ h) (by rfl)

private theorem step863 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,63), (false,44), (false,41), (true,1), (true,5), (true,40), (true,54)] :=
  resolution 9 (pair15 χ h).1 (step678 χ h) (by rfl)

private theorem step864 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,63), (false,44), (false,41), (false,2), (true,1), (true,7), (true,40), (true,54)] :=
  resolution 5 (step863 χ h) (step680 χ h) (by rfl)

private theorem step865 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,63), (false,44), (false,42), (false,41), (false,2), (true,1), (true,7), (true,54)] :=
  resolution 40 (step864 χ h) (pair87 χ h).2 (by rfl)

private theorem step866 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,81), (false,75), (false,63), (false,44), (false,41), (false,10), (false,2), (true,1), (true,7), (true,38), (true,54), (true,72)] :=
  resolution 42 (step862 χ h) (step865 χ h) (by rfl)

private theorem step867 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,81), (false,75), (false,63), (false,44), (false,41), (false,2), (true,1), (true,7), (true,19), (true,38), (true,54), (true,72)] :=
  resolution 10 (pair48 χ h).1 (step866 χ h) (by rfl)

private theorem step868 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,81), (false,75), (false,63), (false,50), (false,44), (false,41), (false,2), (true,1), (true,7), (true,38), (true,54), (true,72)] :=
  resolution 19 (step867 χ h) (pair239 χ h).2 (by rfl)

private theorem step869 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,81), (false,75), (false,63), (false,50), (false,44), (false,41), (false,2), (true,1), (true,7), (true,38), (true,54)] :=
  resolution 72 (step868 χ h) (pair186 χ h).2 (by rfl)

private theorem step870 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,81), (false,75), (false,50), (false,44), (false,41), (false,2), (true,1), (true,7), (true,32), (true,38), (true,54)] :=
  resolution 63 (pair207 χ h).1 (step869 χ h) (by rfl)

private theorem step871 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,81), (false,75), (false,50), (false,44), (false,41), (false,2), (true,1), (true,7), (true,38), (true,54)] :=
  resolution 32 (step870 χ h) (pair117 χ h).2 (by rfl)

private theorem step872 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,81), (false,75), (false,44), (false,41), (false,27), (false,4), (false,2), (true,1), (true,7), (true,38), (true,54), (true,78), (true,80)] :=
  resolution 50 (step855 χ h) (step871 χ h) (by rfl)

private theorem step873 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,81), (false,75), (false,44), (false,41), (false,27), (false,2), (true,1), (true,7), (true,38), (true,54), (true,78), (true,80)] :=
  resolution 4 (pair12 χ h).1 (step872 χ h) (by rfl)

private theorem step874 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,81), (false,75), (false,44), (false,41), (false,27), (false,2), (true,1), (true,38), (true,54), (true,78), (true,80)] :=
  resolution 7 (step873 χ h) (pair251 χ h).2 (by rfl)

private theorem step875 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,81), (false,75), (false,44), (false,41), (false,27), (false,2), (true,1), (true,38), (true,54), (true,80)] :=
  resolution 78 (step874 χ h) (pair174 χ h).2 (by rfl)

private theorem step876 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,81), (false,44), (false,41), (false,27), (false,2), (true,1), (true,38), (true,54), (true,80)] :=
  resolution 75 (pair243 χ h).1 (step875 χ h) (by rfl)

private theorem step877 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,81), (false,44), (false,41), (false,27), (false,2), (true,1), (true,54), (true,80)] :=
  resolution 38 (step876 χ h) (pair93 χ h).2 (by rfl)

private theorem step878 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,81), (false,41), (false,27), (false,2), (true,1), (true,14), (true,54), (true,80)] :=
  resolution 44 (step846 χ h) (step877 χ h) (by rfl)

private theorem step879 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,81), (false,41), (false,27), (false,2), (true,1), (true,14), (true,80)] :=
  resolution 54 (step878 χ h) (pair234 χ h).2 (by rfl)

private theorem step880 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,81), (false,41), (false,2), (true,1), (true,14), (true,80)] :=
  resolution 27 (pair63 χ h).1 (step879 χ h) (by rfl)

private theorem step881 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,8), (false,2), (true,1), (true,9)] :=
  resolution 5 (pair15 χ h).1 (pair13 χ h).2 (by rfl)

private theorem step882 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,8), (false,7), (false,2), (true,1)] :=
  resolution 9 (step881 χ h) (pair11 χ h).2 (by rfl)

private theorem step883 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,7), (false,2), (true,1), (true,17), (true,26)] :=
  resolution 8 (pair57 χ h).1 (step882 χ h) (by rfl)

private theorem step884 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,27), (false,7), (false,2), (true,1), (true,26)] :=
  resolution 17 (step883 χ h) (pair59 χ h).2 (by rfl)

private theorem step885 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,27), (false,2), (true,1), (true,4), (true,26)] :=
  resolution 7 (pair12 χ h).1 (step884 χ h) (by rfl)

private theorem step886 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,27), (false,19), (false,2), (true,1), (true,26)] :=
  resolution 23 (step710 χ h) (pair47 χ h).2 (by rfl)

private theorem step887 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,27), (false,2), (true,1), (true,22), (true,25), (true,26)] :=
  resolution 19 (pair44 χ h).1 (step886 χ h) (by rfl)

private theorem step888 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,27), (false,13), (false,4), (false,2), (true,1), (true,25), (true,26)] :=
  resolution 22 (step887 χ h) (pair52 χ h).2 (by rfl)

private theorem step889 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,27), (false,13), (false,2), (true,1), (true,25), (true,26)] :=
  resolution 4 (step885 χ h) (step888 χ h) (by rfl)

private theorem step890 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,27), (false,2), (true,1), (true,25), (true,26)] :=
  resolution 13 (pair60 χ h).1 (step889 χ h) (by rfl)

private theorem step891 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,2), (true,1), (true,25), (true,26)] :=
  resolution 27 (pair43 χ h).1 (step890 χ h) (by rfl)

private theorem step892 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,81), (false,53), (false,2), (true,1), (true,26)] :=
  resolution 25 (step891 χ h) (pair235 χ h).2 (by rfl)

private theorem step893 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,81), (false,2), (true,1), (true,26), (true,80)] :=
  resolution 53 (pair233 χ h).1 (step892 χ h) (by rfl)

private theorem step894 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,81), (false,14), (false,2), (true,1), (true,80)] :=
  resolution 26 (step893 χ h) (pair61 χ h).2 (by rfl)

private theorem step895 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,81), (false,41), (false,2), (true,1), (true,80)] :=
  resolution 14 (step880 χ h) (step894 χ h) (by rfl)

private theorem step896 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,81), (false,41), (false,2), (true,1)] :=
  resolution 80 (step895 χ h) (pair253 χ h).2 (by rfl)

private theorem step897 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,81), (false,41), (true,1)] :=
  resolution 2 (step816 χ h) (step896 χ h) (by rfl)

private theorem step898 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,41), (true,1)] :=
  resolution 81 (step751 χ h) (step897 χ h) (by rfl)

private theorem step899 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(true,1)] :=
  resolution 41 (step577 χ h) (step898 χ h) (by rfl)

private theorem step900 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,5), (false,1), (true,3), (true,6)] :=
  resolution 9 (pair14 χ h).1 (pair15 χ h).2 (by rfl)

private theorem step901 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,1), (true,3), (true,4), (true,6)] :=
  resolution 5 (pair7 χ h).1 (step900 χ h) (by rfl)

private theorem step902 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,24), (false,15), (false,1), (true,3), (true,4)] :=
  resolution 6 (step901 χ h) (pair54 χ h).2 (by rfl)

private theorem step903 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,15), (false,1), (true,3), (true,4), (true,14)] :=
  resolution 24 (pair55 χ h).1 (step902 χ h) (by rfl)

private theorem step904 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,11), (false,1), (true,3), (true,12)] :=
  resolution 21 (pair50 χ h).1 (pair51 χ h).2 (by rfl)

private theorem step905 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,1), (true,3), (true,10), (true,12)] :=
  resolution 11 (pair19 χ h).1 (step904 χ h) (by rfl)

private theorem step906 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,18), (false,15), (false,1), (true,3), (true,10)] :=
  resolution 12 (step905 χ h) (pair30 χ h).2 (by rfl)

private theorem step907 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,15), (false,1), (true,3), (true,10), (true,14)] :=
  resolution 18 (pair31 χ h).1 (step906 χ h) (by rfl)

private theorem step908 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,19), (false,15), (false,1), (true,3), (true,14)] :=
  resolution 10 (step907 χ h) (pair48 χ h).2 (by rfl)

private theorem step909 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,15), (false,1), (true,3), (true,14), (true,22), (true,25)] :=
  resolution 19 (pair44 χ h).1 (step908 χ h) (by rfl)

private theorem step910 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,15), (false,13), (false,4), (false,1), (true,3), (true,14), (true,25)] :=
  resolution 22 (step909 χ h) (pair52 χ h).2 (by rfl)

private theorem step911 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,15), (false,13), (false,1), (true,3), (true,14), (true,25)] :=
  resolution 4 (step903 χ h) (step910 χ h) (by rfl)

private theorem step912 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,15), (false,13), (false,1), (true,3), (true,14)] :=
  resolution 25 (step911 χ h) (pair60 χ h).2 (by rfl)

private theorem step913 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,15), (false,13), (false,1), (true,3)] :=
  resolution 14 (step912 χ h) (pair23 χ h).2 (by rfl)

private theorem step914 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,15), (false,1), (true,3), (true,41), (true,69)] :=
  resolution 13 (pair215 χ h).1 (step913 χ h) (by rfl)

private theorem step915 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,42), (false,15), (false,1), (true,3), (true,41)] :=
  resolution 69 (step914 χ h) (pair214 χ h).2 (by rfl)

private theorem step916 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,42), (false,1), (true,3), (true,27), (true,41)] :=
  resolution 15 (pair62 χ h).1 (step915 χ h) (by rfl)

private theorem step923 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,5), (false,1), (true,7), (true,8)] :=
  resolution 9 (pair11 χ h).1 (pair15 χ h).2 (by rfl)

private theorem step924 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,5), (false,2), (false,1), (true,7)] :=
  resolution 8 (step923 χ h) (pair13 χ h).2 (by rfl)

private theorem step925 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,79), (false,68), (false,2), (false,1), (true,7), (true,32), (true,78), (true,81)] :=
  resolution 5 (step674 χ h) (step924 χ h) (by rfl)

private theorem step926 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,79), (false,68), (false,1), (true,7), (true,32), (true,41), (true,78), (true,80), (true,81)] :=
  resolution 2 (pair253 χ h).1 (step925 χ h) (by rfl)

private theorem step927 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,68), (false,1), (true,7), (true,32), (true,41), (true,78), (true,80), (true,81)] :=
  resolution 79 (pair171 χ h).1 (step926 χ h) (by rfl)

private theorem step928 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,76), (false,73), (true,55), (true,67)] :=
  resolution 79 (pair188 χ h).1 (pair172 χ h).2 (by rfl)

private theorem step929 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,76), (true,55), (true,67), (true,77), (true,81)] :=
  resolution 73 (pair175 χ h).1 (step928 χ h) (by rfl)

private theorem step930 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(true,55), (true,67), (true,77), (true,78), (true,81)] :=
  resolution 76 (pair167 χ h).1 (step929 χ h) (by rfl)

private theorem step931 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,68), (false,59), (true,55), (true,67), (true,78), (true,81)] :=
  resolution 77 (step930 χ h) (pair181 χ h).2 (by rfl)

private theorem step932 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,68), (true,55), (true,56), (true,62), (true,67), (true,78), (true,81)] :=
  resolution 59 (pair141 χ h).1 (step931 χ h) (by rfl)

private theorem step933 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,68), (false,63), (false,61), (true,55), (true,56), (true,67), (true,78), (true,81)] :=
  resolution 62 (step932 χ h) (pair139 χ h).2 (by rfl)

private theorem step934 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,68), (false,63), (true,55), (true,56), (true,67), (true,71), (true,78), (true,81)] :=
  resolution 61 (pair187 χ h).1 (step933 χ h) (by rfl)

private theorem step935 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,69), (false,68), (false,63), (true,55), (true,56), (true,71), (true,78), (true,81)] :=
  resolution 67 (step934 χ h) (pair151 χ h).2 (by rfl)

private theorem step936 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,68), (false,63), (true,55), (true,56), (true,66), (true,71), (true,72), (true,78), (true,81)] :=
  resolution 69 (pair158 χ h).1 (step935 χ h) (by rfl)

private theorem step937 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,75), (false,68), (false,63), (false,57), (true,55), (true,56), (true,71), (true,72), (true,78), (true,81)] :=
  resolution 66 (step936 χ h) (pair178 χ h).2 (by rfl)

private theorem step938 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,75), (false,68), (false,63), (true,55), (true,56), (true,71), (true,72), (true,78), (true,81)] :=
  resolution 57 (pair131 χ h).1 (step937 χ h) (by rfl)

private theorem step939 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,75), (false,68), (false,65), (false,63), (true,56), (true,71), (true,72), (true,78), (true,81)] :=
  resolution 55 (step938 χ h) (pair179 χ h).2 (by rfl)

private theorem step940 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,75), (false,68), (false,65), (false,63), (true,56), (true,72), (true,78), (true,81)] :=
  resolution 71 (step939 χ h) (pair157 χ h).2 (by rfl)

private theorem step941 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,75), (false,68), (false,63), (true,11), (true,38), (true,56), (true,72), (true,78), (true,81)] :=
  resolution 65 (pair209 χ h).1 (step940 χ h) (by rfl)

private theorem step942 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,75), (false,68), (false,63), (false,21), (false,1), (true,38), (true,56), (true,72), (true,78), (true,81)] :=
  resolution 11 (step941 χ h) (pair51 χ h).2 (by rfl)

private theorem step943 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,75), (false,68), (false,63), (false,1), (true,19), (true,20), (true,38), (true,56), (true,72), (true,78), (true,81)] :=
  resolution 21 (pair35 χ h).1 (step942 χ h) (by rfl)

private theorem step944 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,80), (false,75), (false,68), (false,63), (false,50), (false,1), (true,19), (true,38), (true,56), (true,72), (true,78), (true,81)] :=
  resolution 20 (step943 χ h) (pair237 χ h).2 (by rfl)

private theorem step945 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,80), (false,75), (false,68), (false,63), (false,50), (false,1), (true,19), (true,38), (true,72), (true,78), (true,81)] :=
  resolution 56 (step944 χ h) (pair189 χ h).2 (by rfl)

private theorem step946 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,75), (false,68), (false,63), (false,50), (false,1), (true,7), (true,19), (true,32), (true,38), (true,41), (true,72), (true,78), (true,81)] :=
  resolution 80 (step927 χ h) (step945 χ h) (by rfl)

private theorem step947 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,75), (false,68), (false,63), (false,50), (false,4), (false,1), (true,19), (true,32), (true,38), (true,41), (true,72), (true,78), (true,81)] :=
  resolution 7 (step946 χ h) (pair12 χ h).2 (by rfl)

private theorem step948 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,75), (false,68), (false,63), (false,50), (false,1), (true,19), (true,32), (true,38), (true,41), (true,72), (true,78), (true,81)] :=
  resolution 4 (pair247 χ h).1 (step947 χ h) (by rfl)

private theorem step949 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,75), (false,68), (false,63), (false,50), (false,1), (true,19), (true,32), (true,41), (true,72), (true,78), (true,81)] :=
  resolution 38 (step948 χ h) (pair243 χ h).2 (by rfl)

private theorem step950 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,68), (false,63), (false,50), (false,1), (true,19), (true,32), (true,41), (true,72), (true,78), (true,81)] :=
  resolution 75 (pair174 χ h).1 (step949 χ h) (by rfl)

private theorem step951 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,42), (false,33), (true,31), (true,41)] :=
  resolution 51 (pair119 χ h).1 (pair118 χ h).2 (by rfl)

private theorem step952 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,42), (true,31), (true,32), (true,41)] :=
  resolution 33 (pair71 χ h).1 (step951 χ h) (by rfl)

private theorem step953 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,61), (false,42), (false,1), (true,32), (true,41)] :=
  resolution 31 (step952 χ h) (pair204 χ h).2 (by rfl)

private theorem step954 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,42), (false,1), (true,32), (true,41), (true,55), (true,58)] :=
  resolution 61 (pair140 χ h).1 (step953 χ h) (by rfl)

private theorem step955 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,63), (false,59), (false,42), (false,1), (true,32), (true,41), (true,58)] :=
  resolution 55 (step954 χ h) (pair143 χ h).2 (by rfl)

private theorem step956 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,63), (false,42), (false,1), (true,32), (true,41), (true,58), (true,60)] :=
  resolution 59 (pair135 χ h).1 (step955 χ h) (by rfl)

private theorem step957 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,63), (false,57), (false,42), (false,1), (true,32), (true,41), (true,58)] :=
  resolution 60 (step956 χ h) (pair142 χ h).2 (by rfl)

private theorem step958 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,63), (false,42), (false,1), (true,32), (true,41), (true,58), (true,69), (true,81)] :=
  resolution 57 (pair190 χ h).1 (step957 χ h) (by rfl)

private theorem step959 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,63), (false,42), (false,15), (false,1), (true,32), (true,41), (true,58), (true,81)] :=
  resolution 69 (step958 χ h) (pair214 χ h).2 (by rfl)

private theorem step960 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,63), (false,42), (false,1), (true,13), (true,14), (true,32), (true,41), (true,58), (true,81)] :=
  resolution 15 (pair23 χ h).1 (step959 χ h) (by rfl)

private theorem step961 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,63), (false,42), (false,25), (false,1), (true,14), (true,32), (true,41), (true,58), (true,81)] :=
  resolution 13 (step960 χ h) (pair60 χ h).2 (by rfl)

private theorem step962 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,63), (false,42), (false,1), (true,14), (true,19), (true,22), (true,32), (true,41), (true,58), (true,81)] :=
  resolution 25 (pair44 χ h).1 (step961 χ h) (by rfl)

private theorem step963 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,78), (false,63), (false,50), (false,42), (false,1), (true,14), (true,19), (true,32), (true,41), (true,58), (true,81)] :=
  resolution 22 (step962 χ h) (pair231 χ h).2 (by rfl)

private theorem step964 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,78), (false,68), (false,63), (false,50), (false,42), (false,1), (true,14), (true,19), (true,32), (true,41), (true,81)] :=
  resolution 58 (step963 χ h) (pair183 χ h).2 (by rfl)

private theorem step965 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,68), (false,63), (false,50), (false,42), (false,1), (true,14), (true,19), (true,32), (true,41), (true,72), (true,81)] :=
  resolution 78 (step950 χ h) (step964 χ h) (by rfl)

private theorem step966 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,68), (false,63), (false,50), (false,42), (false,10), (false,1), (true,14), (true,32), (true,41), (true,72), (true,81)] :=
  resolution 19 (step965 χ h) (pair48 χ h).2 (by rfl)

private theorem step967 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,68), (false,63), (false,50), (false,42), (false,1), (true,14), (true,32), (true,41), (true,72), (true,81)] :=
  resolution 10 (pair223 χ h).1 (step966 χ h) (by rfl)

private theorem step968 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,68), (false,63), (false,42), (false,1), (true,14), (true,32), (true,41), (true,72), (true,81)] :=
  resolution 50 (pair117 χ h).1 (step967 χ h) (by rfl)

private theorem step969 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,68), (false,63), (false,42), (false,1), (true,14), (true,41), (true,72), (true,81)] :=
  resolution 32 (step968 χ h) (pair207 χ h).2 (by rfl)

private theorem step970 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,68), (false,42), (false,1), (true,14), (true,41), (true,72), (true,81)] :=
  resolution 63 (pair186 χ h).1 (step969 χ h) (by rfl)

private theorem step971 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,57), (false,1), (true,28), (true,30)] :=
  resolution 29 (pair67 χ h).1 (pair195 χ h).2 (by rfl)

private theorem step972 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,57), (false,54), (false,42), (false,1), (true,28)] :=
  resolution 30 (step971 χ h) (pair126 χ h).2 (by rfl)

private theorem step973 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,57), (false,42), (false,1), (true,28), (true,41)] :=
  resolution 54 (pair127 χ h).1 (step972 χ h) (by rfl)

private theorem step974 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,57), (false,55), (false,42), (false,1), (true,41)] :=
  resolution 28 (step973 χ h) (pair192 χ h).2 (by rfl)

private theorem step975 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,57), (false,42), (false,1), (true,41), (true,65), (true,75)] :=
  resolution 55 (pair179 χ h).1 (step974 χ h) (by rfl)

private theorem step976 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,66), (false,57), (false,42), (false,1), (true,41), (true,65)] :=
  resolution 75 (step975 χ h) (pair178 χ h).2 (by rfl)

private theorem step977 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,66), (false,42), (false,1), (true,41), (true,65), (true,69), (true,81)] :=
  resolution 57 (pair190 χ h).1 (step976 χ h) (by rfl)

private theorem step978 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,42), (false,1), (true,41), (true,64), (true,65), (true,69), (true,81)] :=
  resolution 66 (pair147 χ h).1 (step977 χ h) (by rfl)

private theorem step979 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,71), (false,68), (false,42), (false,1), (true,41), (true,64), (true,69), (true,81)] :=
  resolution 65 (step978 χ h) (pair157 χ h).2 (by rfl)

private theorem step980 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,71), (false,68), (false,67), (false,42), (false,1), (true,41), (true,64), (true,81)] :=
  resolution 69 (step979 χ h) (pair151 χ h).2 (by rfl)

private theorem step981 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,71), (false,68), (false,42), (false,1), (true,41), (true,64), (true,70), (true,81)] :=
  resolution 67 (pair156 χ h).1 (step980 χ h) (by rfl)

private theorem step982 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,72), (false,71), (false,68), (false,42), (false,1), (true,41), (true,64), (true,81)] :=
  resolution 70 (step981 χ h) (pair155 χ h).2 (by rfl)

private theorem step983 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,72), (false,68), (false,42), (false,1), (true,11), (true,41), (true,64), (true,81)] :=
  resolution 71 (pair221 χ h).1 (step982 χ h) (by rfl)

private theorem step984 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,72), (false,68), (false,42), (false,21), (false,1), (true,41), (true,64), (true,81)] :=
  resolution 11 (step983 χ h) (pair51 χ h).2 (by rfl)

private theorem step985 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,72), (false,68), (false,42), (false,1), (true,3), (true,12), (true,41), (true,64), (true,81)] :=
  resolution 21 (pair50 χ h).1 (step984 χ h) (by rfl)

private theorem step986 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,72), (false,68), (false,42), (false,1), (true,3), (true,41), (true,64), (true,81)] :=
  resolution 12 (step985 χ h) (pair222 χ h).2 (by rfl)

private theorem step987 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,72), (false,68), (false,42), (false,1), (true,3), (true,41), (true,81)] :=
  resolution 64 (step986 χ h) (pair159 χ h).2 (by rfl)

private theorem step988 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,68), (false,42), (false,1), (true,3), (true,14), (true,41), (true,81)] :=
  resolution 72 (step970 χ h) (step987 χ h) (by rfl)

private theorem step989 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,42), (false,1), (true,3), (true,14), (true,41), (true,81)] :=
  resolution 68 (pair213 χ h).1 (step988 χ h) (by rfl)

private theorem step990 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,42), (false,27), (false,1), (true,3), (true,41), (true,81)] :=
  resolution 14 (step989 χ h) (pair63 χ h).2 (by rfl)

private theorem step991 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,42), (false,1), (true,3), (true,41), (true,81)] :=
  resolution 27 (step916 χ h) (step990 χ h) (by rfl)

private theorem step992 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,1), (true,3), (true,41), (true,81)] :=
  resolution 42 (pair254 χ h).1 (step991 χ h) (by rfl)

private theorem step993 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,21), (false,1), (true,2), (true,20)] :=
  resolution 11 (pair49 χ h).1 (pair51 χ h).2 (by rfl)

private theorem step994 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,1), (true,2), (true,19), (true,20)] :=
  resolution 21 (pair35 χ h).1 (step993 χ h) (by rfl)

private theorem step995 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,26), (false,23), (false,1), (true,2), (true,19)] :=
  resolution 20 (step994 χ h) (pair45 χ h).2 (by rfl)

private theorem step996 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,26), (false,1), (true,2), (true,19), (true,27)] :=
  resolution 23 (pair47 χ h).1 (step995 χ h) (by rfl)

private theorem step997 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,26), (false,25), (false,22), (false,1), (true,2), (true,27)] :=
  resolution 19 (step996 χ h) (pair44 χ h).2 (by rfl)

private theorem step998 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,26), (false,25), (false,1), (true,2), (true,4), (true,13), (true,27)] :=
  resolution 22 (pair52 χ h).1 (step997 χ h) (by rfl)

private theorem step999 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,9), (false,1), (true,2), (true,8)] :=
  resolution 5 (pair13 χ h).1 (pair15 χ h).2 (by rfl)

private theorem step1000 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,1), (true,2), (true,7), (true,8)] :=
  resolution 9 (pair11 χ h).1 (step999 χ h) (by rfl)

private theorem step1001 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,26), (false,17), (false,1), (true,2), (true,7)] :=
  resolution 8 (step1000 χ h) (pair57 χ h).2 (by rfl)

private theorem step1002 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,26), (false,1), (true,2), (true,7), (true,27)] :=
  resolution 17 (pair59 χ h).1 (step1001 χ h) (by rfl)

private theorem step1003 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,26), (false,4), (false,1), (true,2), (true,27)] :=
  resolution 7 (step1002 χ h) (pair12 χ h).2 (by rfl)

private theorem step1004 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,26), (false,25), (false,1), (true,2), (true,13), (true,27)] :=
  resolution 4 (step998 χ h) (step1003 χ h) (by rfl)

private theorem step1005 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,26), (false,25), (false,1), (true,2), (true,27)] :=
  resolution 13 (step1004 χ h) (pair60 χ h).2 (by rfl)

private theorem step1006 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,26), (false,25), (false,1), (true,2)] :=
  resolution 27 (step1005 χ h) (pair43 χ h).2 (by rfl)

private theorem step1007 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,26), (false,1), (true,2), (true,53), (true,81)] :=
  resolution 25 (pair235 χ h).1 (step1006 χ h) (by rfl)

private theorem step1008 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,80), (false,26), (false,1), (true,2), (true,81)] :=
  resolution 53 (step1007 χ h) (pair233 χ h).2 (by rfl)

private theorem step1009 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,80), (false,1), (true,2), (true,14), (true,81)] :=
  resolution 26 (pair61 χ h).1 (step1008 χ h) (by rfl)

private theorem step1010 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,47), (false,38), (true,41), (true,53)] :=
  resolution 29 (pair125 χ h).1 (pair113 χ h).2 (by rfl)

private theorem step1011 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,38), (true,41), (true,50), (true,53)] :=
  resolution 47 (pair109 χ h).1 (step1010 χ h) (by rfl)

private theorem step1012 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,54), (false,52), (false,38), (true,41), (true,50)] :=
  resolution 53 (step1011 χ h) (pair107 χ h).2 (by rfl)

private theorem step1013 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,54), (false,38), (true,28), (true,40), (true,41), (true,50)] :=
  resolution 52 (pair124 χ h).1 (step1012 χ h) (by rfl)

private theorem step1014 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,54), (false,43), (false,38), (false,37), (true,28), (true,41), (true,50)] :=
  resolution 40 (step1013 χ h) (pair92 χ h).2 (by rfl)

private theorem step1015 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,54), (false,43), (false,38), (true,28), (true,41), (true,45), (true,50)] :=
  resolution 37 (pair95 χ h).1 (step1014 χ h) (by rfl)

private theorem step1016 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,54), (false,38), (true,28), (true,41), (true,44), (true,45), (true,50)] :=
  resolution 43 (pair91 χ h).1 (step1015 χ h) (by rfl)

private theorem step1017 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,54), (false,38), (false,36), (true,28), (true,41), (true,44), (true,50)] :=
  resolution 45 (step1016 χ h) (pair122 χ h).2 (by rfl)

private theorem step1018 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,54), (false,38), (false,36), (false,32), (true,41), (true,44), (true,50)] :=
  resolution 28 (step1017 χ h) (pair79 χ h).2 (by rfl)

private theorem step1019 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,54), (false,38), (false,32), (true,9), (true,41), (true,44), (true,50), (true,63)] :=
  resolution 36 (pair202 χ h).1 (step1018 χ h) (by rfl)

private theorem step1020 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,54), (false,38), (false,32), (false,8), (false,7), (true,41), (true,44), (true,50), (true,63)] :=
  resolution 9 (step1019 χ h) (pair11 χ h).2 (by rfl)

private theorem step1021 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,54), (false,38), (false,32), (false,7), (true,2), (true,5), (true,41), (true,44), (true,50), (true,63)] :=
  resolution 8 (pair13 χ h).1 (step1020 χ h) (by rfl)

private theorem step1022 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,54), (false,38), (true,9), (true,28), (true,41), (true,44), (true,50), (true,63)] :=
  resolution 36 (pair202 χ h).1 (step1017 χ h) (by rfl)

private theorem step1023 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,55), (false,54), (false,38), (false,1), (true,9), (true,41), (true,44), (true,50), (true,63)] :=
  resolution 28 (step1022 χ h) (pair192 χ h).2 (by rfl)

private theorem step1024 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,54), (false,38), (false,1), (true,9), (true,41), (true,44), (true,50), (true,59), (true,63)] :=
  resolution 55 (pair143 χ h).1 (step1023 χ h) (by rfl)

private theorem step1025 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,54), (false,38), (false,32), (false,5), (false,1), (true,9), (true,41), (true,44), (true,50), (true,63)] :=
  resolution 59 (step1024 χ h) (pair197 χ h).2 (by rfl)

private theorem step1026 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,54), (false,38), (false,32), (false,5), (false,1), (true,41), (true,44), (true,50), (true,63)] :=
  resolution 9 (step1025 χ h) (pair15 χ h).2 (by rfl)

private theorem step1027 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,54), (false,38), (false,32), (false,7), (false,1), (true,2), (true,41), (true,44), (true,50), (true,63)] :=
  resolution 5 (step1021 χ h) (step1026 χ h) (by rfl)

private theorem step1028 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,54), (false,38), (false,32), (false,7), (false,1), (true,2), (true,41), (true,44), (true,50)] :=
  resolution 63 (step1027 χ h) (pair207 χ h).2 (by rfl)

private theorem step1029 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,54), (false,38), (false,7), (false,1), (true,2), (true,41), (true,44), (true,50)] :=
  resolution 32 (pair117 χ h).1 (step1028 χ h) (by rfl)

private theorem step1030 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,72), (false,29), (false,1), (true,75), (true,81)] :=
  resolution 57 (step606 χ h) (pair195 χ h).2 (by rfl)

private theorem step1031 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,72), (false,1), (true,41), (true,53), (true,75), (true,81)] :=
  resolution 29 (pair125 χ h).1 (step1030 χ h) (by rfl)

private theorem step1032 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,80), (false,72), (false,26), (false,1), (true,41), (true,75), (true,81)] :=
  resolution 53 (step1031 χ h) (pair233 χ h).2 (by rfl)

private theorem step1033 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,80), (false,26), (false,1), (true,10), (true,41), (true,75), (true,81)] :=
  resolution 72 (pair223 χ h).1 (step1032 χ h) (by rfl)

private theorem step1034 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,80), (false,26), (false,19), (false,1), (true,41), (true,75), (true,81)] :=
  resolution 10 (step1033 χ h) (pair48 χ h).2 (by rfl)

private theorem step1035 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,80), (false,26), (false,1), (true,22), (true,25), (true,41), (true,75), (true,81)] :=
  resolution 19 (pair44 χ h).1 (step1034 χ h) (by rfl)

private theorem step1036 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,80), (false,1), (true,22), (true,25), (true,27), (true,41), (true,75), (true,81)] :=
  resolution 26 (pair43 χ h).1 (step1035 χ h) (by rfl)

private theorem step1037 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,80), (false,13), (false,1), (true,22), (true,27), (true,41), (true,75), (true,81)] :=
  resolution 25 (step1036 χ h) (pair60 χ h).2 (by rfl)

private theorem step1038 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,80), (false,1), (true,4), (true,22), (true,27), (true,41), (true,75), (true,81)] :=
  resolution 13 (pair52 χ h).1 (step1037 χ h) (by rfl)

private theorem step1039 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,80), (false,78), (false,50), (false,1), (true,4), (true,27), (true,41), (true,75), (true,81)] :=
  resolution 22 (step1038 χ h) (pair231 χ h).2 (by rfl)

private theorem step1040 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,80), (false,78), (false,54), (false,38), (false,7), (false,1), (true,2), (true,4), (true,27), (true,41), (true,44), (true,75), (true,81)] :=
  resolution 50 (step1029 χ h) (step1039 χ h) (by rfl)

private theorem step1041 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,80), (false,78), (false,54), (false,38), (false,7), (false,1), (true,2), (true,27), (true,41), (true,44), (true,75), (true,81)] :=
  resolution 4 (step1040 χ h) (pair12 χ h).2 (by rfl)

private theorem step1042 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,80), (false,78), (false,54), (false,38), (false,1), (true,2), (true,27), (true,41), (true,44), (true,75), (true,81)] :=
  resolution 7 (pair251 χ h).1 (step1041 χ h) (by rfl)

private theorem step1043 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,80), (false,54), (false,38), (false,1), (true,2), (true,27), (true,41), (true,44), (true,75), (true,81)] :=
  resolution 78 (pair174 χ h).1 (step1042 χ h) (by rfl)

private theorem step1044 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,80), (false,54), (false,38), (false,1), (true,2), (true,27), (true,41), (true,44), (true,81)] :=
  resolution 75 (step1043 χ h) (pair243 χ h).2 (by rfl)

private theorem step1045 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,80), (false,54), (false,1), (true,2), (true,27), (true,41), (true,44), (true,81)] :=
  resolution 38 (pair93 χ h).1 (step1044 χ h) (by rfl)

private theorem step1046 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,63), (false,7), (true,8), (true,62)] :=
  resolution 35 (pair201 χ h).1 (pair203 χ h).2 (by rfl)

private theorem step1047 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,7), (true,8), (true,61), (true,62)] :=
  resolution 63 (pair139 χ h).1 (step1046 χ h) (by rfl)

private theorem step1048 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,80), (false,71), (false,7), (true,8), (true,61)] :=
  resolution 62 (step1047 χ h) (pair185 χ h).2 (by rfl)

private theorem step1049 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,80), (false,7), (true,8), (true,61), (true,81)] :=
  resolution 71 (pair187 χ h).1 (step1048 χ h) (by rfl)

private theorem step1050 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,80), (false,31), (false,7), (false,1), (true,8), (true,81)] :=
  resolution 61 (step1049 χ h) (pair204 χ h).2 (by rfl)

private theorem step1051 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,80), (false,7), (false,1), (true,8), (true,28), (true,34), (true,81)] :=
  resolution 31 (pair76 χ h).1 (step1050 χ h) (by rfl)

private theorem step1052 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,80), (false,48), (false,38), (false,7), (false,1), (true,8), (true,34), (true,81)] :=
  resolution 28 (step1051 χ h) (pair115 χ h).2 (by rfl)

private theorem step1053 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,80), (false,38), (false,7), (false,1), (true,8), (true,34), (true,46), (true,47), (true,81)] :=
  resolution 48 (pair99 χ h).1 (step1052 χ h) (by rfl)

private theorem step1054 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,80), (false,54), (false,50), (false,38), (false,7), (false,1), (true,8), (true,34), (true,47), (true,81)] :=
  resolution 46 (step1053 χ h) (pair111 χ h).2 (by rfl)

private theorem step1055 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,80), (false,54), (false,38), (false,7), (false,1), (true,8), (true,34), (true,47), (true,53), (true,81)] :=
  resolution 50 (pair109 χ h).1 (step1054 χ h) (by rfl)

private theorem step1056 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,80), (false,54), (false,38), (false,29), (false,7), (false,1), (true,8), (true,34), (true,53), (true,81)] :=
  resolution 47 (step1055 χ h) (pair113 χ h).2 (by rfl)

private theorem step1057 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,80), (false,54), (false,29), (false,7), (false,1), (true,8), (true,10), (true,34), (true,53), (true,66), (true,81)] :=
  resolution 38 (pair211 χ h).1 (step1056 χ h) (by rfl)

private theorem step1058 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,80), (false,72), (false,69), (false,54), (false,29), (false,7), (false,1), (true,8), (true,10), (true,34), (true,53), (true,81)] :=
  resolution 66 (step1057 χ h) (pair158 χ h).2 (by rfl)

private theorem step1059 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,80), (false,72), (false,54), (false,29), (false,7), (false,1), (true,8), (true,10), (true,34), (true,53), (true,57), (true,81)] :=
  resolution 69 (pair190 χ h).1 (step1058 χ h) (by rfl)

private theorem step1060 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,80), (false,72), (false,54), (false,29), (false,7), (false,1), (true,8), (true,10), (true,34), (true,53), (true,81)] :=
  resolution 57 (step1059 χ h) (pair195 χ h).2 (by rfl)

private theorem step1061 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,80), (false,72), (false,54), (false,7), (false,1), (true,8), (true,10), (true,34), (true,41), (true,53), (true,81)] :=
  resolution 29 (pair125 χ h).1 (step1060 χ h) (by rfl)

private theorem step1062 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,80), (false,72), (false,54), (false,26), (false,7), (false,1), (true,8), (true,10), (true,34), (true,41), (true,81)] :=
  resolution 53 (step1061 χ h) (pair233 χ h).2 (by rfl)

private theorem step1063 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,80), (false,72), (false,54), (false,7), (false,1), (true,8), (true,10), (true,25), (true,27), (true,34), (true,41), (true,81)] :=
  resolution 26 (pair43 χ h).1 (step1062 χ h) (by rfl)

private theorem step1064 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,80), (false,72), (false,54), (false,13), (false,7), (false,1), (true,8), (true,10), (true,27), (true,34), (true,41), (true,81)] :=
  resolution 25 (step1063 χ h) (pair60 χ h).2 (by rfl)

private theorem step1065 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,80), (false,72), (false,54), (false,7), (false,1), (true,8), (true,10), (true,16), (true,27), (true,34), (true,41), (true,81)] :=
  resolution 13 (pair28 χ h).1 (step1064 χ h) (by rfl)

private theorem step1066 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,80), (false,72), (false,54), (false,44), (false,7), (false,1), (true,8), (true,10), (true,27), (true,34), (true,41), (true,81)] :=
  resolution 16 (step1065 χ h) (pair219 χ h).2 (by rfl)

private theorem step1067 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,80), (false,54), (false,44), (false,7), (false,1), (true,8), (true,10), (true,27), (true,34), (true,41), (true,81)] :=
  resolution 72 (pair223 χ h).1 (step1066 χ h) (by rfl)

private theorem step1068 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,80), (false,54), (false,44), (false,19), (false,7), (false,1), (true,8), (true,27), (true,34), (true,41), (true,81)] :=
  resolution 10 (step1067 χ h) (pair48 χ h).2 (by rfl)

private theorem step1069 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,80), (false,54), (false,44), (false,7), (false,1), (true,8), (true,23), (true,27), (true,34), (true,41), (true,81)] :=
  resolution 19 (pair47 χ h).1 (step1068 χ h) (by rfl)

private theorem step1070 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,80), (false,54), (false,44), (false,14), (false,7), (false,5), (false,1), (true,8), (true,27), (true,34), (true,41), (true,81)] :=
  resolution 23 (step1069 χ h) (pair53 χ h).2 (by rfl)

private theorem step1071 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,80), (false,54), (false,44), (false,14), (false,5), (false,1), (true,8), (true,9), (true,27), (true,34), (true,41), (true,81)] :=
  resolution 7 (pair11 χ h).1 (step1070 χ h) (by rfl)

private theorem step1072 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,80), (false,54), (false,44), (false,14), (false,5), (false,1), (true,8), (true,27), (true,34), (true,41), (true,81)] :=
  resolution 9 (step1071 χ h) (pair15 χ h).2 (by rfl)

private theorem step1073 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,80), (false,54), (false,44), (false,14), (false,1), (true,2), (true,8), (true,27), (true,34), (true,41), (true,81)] :=
  resolution 5 (pair13 χ h).1 (step1072 χ h) (by rfl)

private theorem step1074 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,80), (false,54), (false,44), (false,14), (false,1), (true,2), (true,27), (true,34), (true,41), (true,81)] :=
  resolution 8 (step1073 χ h) (pair249 χ h).2 (by rfl)

private theorem step1075 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,80), (false,54), (false,44), (false,14), (false,1), (true,2), (true,27), (true,41), (true,81)] :=
  resolution 34 (step1074 χ h) (pair123 χ h).2 (by rfl)

private theorem step1076 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,80), (false,54), (false,14), (false,1), (true,2), (true,27), (true,41), (true,81)] :=
  resolution 44 (step1045 χ h) (step1075 χ h) (by rfl)

private theorem step1077 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,80), (false,14), (false,1), (true,2), (true,27), (true,41), (true,81)] :=
  resolution 54 (pair234 χ h).1 (step1076 χ h) (by rfl)

private theorem step1078 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,80), (false,14), (false,1), (true,2), (true,41), (true,81)] :=
  resolution 27 (step1077 χ h) (pair63 χ h).2 (by rfl)

private theorem step1079 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,80), (false,1), (true,2), (true,41), (true,81)] :=
  resolution 14 (step1009 χ h) (step1078 χ h) (by rfl)

private theorem step1080 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,1), (true,2), (true,41), (true,81)] :=
  resolution 80 (pair253 χ h).1 (step1079 χ h) (by rfl)

private theorem step1081 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,3), (false,1), (true,41), (true,81)] :=
  resolution 2 (step1080 χ h) (pair3 χ h).2 (by rfl)

private theorem step1082 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,1), (true,41), (true,81)] :=
  resolution 3 (step992 χ h) (step1081 χ h) (by rfl)

private theorem step1083 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,50), (false,46), (true,34), (true,44)] :=
  resolution 54 (pair123 χ h).1 (pair111 χ h).2 (by rfl)

private theorem step1084 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,50), (true,34), (true,44), (true,47), (true,48)] :=
  resolution 46 (pair99 χ h).1 (step1083 χ h) (by rfl)

private theorem step1085 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,53), (false,50), (true,34), (true,44), (true,48)] :=
  resolution 47 (step1084 χ h) (pair109 χ h).2 (by rfl)

private theorem step1086 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,53), (true,32), (true,34), (true,41), (true,44), (true,48)] :=
  resolution 50 (pair117 χ h).1 (step1085 χ h) (by rfl)

private theorem step1087 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,53), (false,38), (false,28), (true,32), (true,34), (true,41), (true,44)] :=
  resolution 48 (step1086 χ h) (pair115 χ h).2 (by rfl)

private theorem step1088 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,53), (false,38), (false,36), (false,28), (true,34), (true,41), (true,44)] :=
  resolution 32 (step1087 χ h) (pair79 χ h).2 (by rfl)

private theorem step1089 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,53), (false,38), (false,36), (true,29), (true,30), (true,34), (true,41), (true,44)] :=
  resolution 28 (pair67 χ h).1 (step1088 χ h) (by rfl)

private theorem step1090 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,53), (false,38), (false,36), (false,33), (true,29), (true,34), (true,41), (true,44)] :=
  resolution 30 (step1089 χ h) (pair78 χ h).2 (by rfl)

private theorem step1091 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,53), (false,38), (false,36), (false,35), (false,33), (true,29), (true,41), (true,44)] :=
  resolution 34 (step1090 χ h) (pair75 χ h).2 (by rfl)

private theorem step1092 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,53), (false,38), (false,35), (false,33), (true,9), (true,29), (true,41), (true,44), (true,63)] :=
  resolution 36 (pair202 χ h).1 (step1091 χ h) (by rfl)

private theorem step1093 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,53), (false,35), (false,33), (true,9), (true,29), (true,41), (true,44), (true,63)] :=
  resolution 38 (pair93 χ h).1 (step1092 χ h) (by rfl)

private theorem step1094 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,53), (false,35), (false,33), (true,9), (true,29), (true,41), (true,63)] :=
  resolution 44 (step1093 χ h) (pair121 χ h).2 (by rfl)

private theorem step1095 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,35), (false,33), (true,9), (true,29), (true,41), (true,63)] :=
  resolution 53 (pair125 χ h).1 (step1094 χ h) (by rfl)

private theorem step1096 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,57), (false,35), (false,33), (false,1), (true,9), (true,41), (true,63)] :=
  resolution 29 (step1095 χ h) (pair195 χ h).2 (by rfl)

private theorem step1097 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,35), (false,33), (false,1), (true,9), (true,41), (true,60), (true,63)] :=
  resolution 57 (pair142 χ h).1 (step1096 χ h) (by rfl)

private theorem step1098 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,35), (false,33), (false,6), (false,1), (true,9), (true,41), (true,63)] :=
  resolution 60 (step1097 χ h) (pair198 χ h).2 (by rfl)

private theorem step1099 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,35), (false,33), (false,1), (true,3), (true,9), (true,41), (true,63)] :=
  resolution 6 (pair14 χ h).1 (step1098 χ h) (by rfl)

private theorem step1100 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,51), (false,33), (true,39), (true,45)] :=
  resolution 42 (pair94 χ h).1 (pair118 χ h).2 (by rfl)

private theorem step1101 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,51), (false,38), (false,37), (false,33), (true,45)] :=
  resolution 39 (step1100 χ h) (pair83 χ h).2 (by rfl)

private theorem step1102 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,51), (false,37), (false,33), (true,28), (true,45), (true,48)] :=
  resolution 38 (pair115 χ h).1 (step1101 χ h) (by rfl)

private theorem step1103 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,54), (false,51), (false,37), (false,33), (true,28), (true,45)] :=
  resolution 48 (step1102 χ h) (pair110 χ h).2 (by rfl)

private theorem step1104 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,54), (false,37), (false,33), (true,28), (true,31), (true,41), (true,45)] :=
  resolution 51 (pair119 χ h).1 (step1103 χ h) (by rfl)

private theorem step1105 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,54), (false,37), (false,33), (false,32), (true,28), (true,41), (true,45)] :=
  resolution 31 (step1104 χ h) (pair71 χ h).2 (by rfl)

private theorem step1106 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,54), (false,37), (false,33), (true,28), (true,41), (true,45), (true,50)] :=
  resolution 32 (pair117 χ h).1 (step1105 χ h) (by rfl)

private theorem step1107 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,54), (false,46), (false,37), (false,33), (true,28), (true,41), (true,45)] :=
  resolution 50 (step1106 χ h) (pair111 χ h).2 (by rfl)

private theorem step1108 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,46), (false,37), (false,33), (true,28), (true,41), (true,45)] :=
  resolution 54 (pair127 χ h).1 (step1107 χ h) (by rfl)

private theorem step1109 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,46), (false,37), (false,33), (true,41), (true,45)] :=
  resolution 28 (step1108 χ h) (pair112 χ h).2 (by rfl)

private theorem step1110 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,37), (false,33), (true,19), (true,41), (true,45), (true,73)] :=
  resolution 46 (pair224 χ h).1 (step1109 χ h) (by rfl)

private theorem step1111 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,44), (false,35), (true,29), (true,41)] :=
  resolution 53 (pair125 χ h).1 (pair121 χ h).2 (by rfl)

private theorem step1112 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,35), (true,29), (true,41), (true,43), (true,45)] :=
  resolution 44 (pair91 χ h).1 (step1111 χ h) (by rfl)

private theorem step1113 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,40), (false,37), (false,35), (true,29), (true,41), (true,45)] :=
  resolution 43 (step1112 χ h) (pair92 χ h).2 (by rfl)

private theorem step1114 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,37), (false,35), (true,29), (true,41), (true,42), (true,45)] :=
  resolution 40 (pair87 χ h).1 (step1113 χ h) (by rfl)

private theorem step1115 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,51), (false,37), (false,35), (false,33), (true,29), (true,41), (true,45)] :=
  resolution 42 (step1114 χ h) (pair118 χ h).2 (by rfl)

private theorem step1116 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,37), (false,35), (false,33), (true,29), (true,31), (true,41), (true,45)] :=
  resolution 51 (pair119 χ h).1 (step1115 χ h) (by rfl)

private theorem step1117 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,37), (false,35), (false,33), (false,32), (true,31), (true,41), (true,45)] :=
  resolution 29 (step1116 χ h) (pair77 χ h).2 (by rfl)

private theorem step1118 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,37), (false,35), (false,33), (false,32), (true,41), (true,45)] :=
  resolution 31 (step1117 χ h) (pair71 χ h).2 (by rfl)

private theorem step1119 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,37), (false,35), (false,33), (true,41), (true,45), (true,50)] :=
  resolution 32 (pair117 χ h).1 (step1118 χ h) (by rfl)

private theorem step1120 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,81), (false,37), (false,35), (false,33), (false,19), (true,41), (true,45)] :=
  resolution 50 (step1119 χ h) (pair239 χ h).2 (by rfl)

private theorem step1121 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,81), (false,37), (false,35), (false,33), (true,41), (true,45), (true,73)] :=
  resolution 19 (step1110 χ h) (step1120 χ h) (by rfl)

private theorem step1122 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,81), (false,35), (false,33), (true,41), (true,45), (true,73)] :=
  resolution 37 (pair95 χ h).1 (step1121 χ h) (by rfl)

private theorem step1123 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,81), (false,35), (false,33), (false,9), (true,41), (true,73)] :=
  resolution 45 (step1122 χ h) (pair250 χ h).2 (by rfl)

private theorem step1124 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,81), (false,77), (false,35), (false,33), (false,9), (true,41)] :=
  resolution 73 (step1123 χ h) (pair175 χ h).2 (by rfl)

private theorem step1125 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,81), (false,35), (false,33), (false,9), (true,5), (true,41)] :=
  resolution 77 (pair245 χ h).1 (step1124 χ h) (by rfl)

private theorem step1126 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,81), (false,35), (false,33), (false,9), (false,1), (true,41)] :=
  resolution 5 (step1125 χ h) (pair15 χ h).2 (by rfl)

private theorem step1127 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,81), (false,35), (false,33), (false,1), (true,3), (true,41), (true,63)] :=
  resolution 9 (step1099 χ h) (step1126 χ h) (by rfl)

private theorem step1128 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,81), (false,35), (false,1), (true,3), (true,41), (true,63)] :=
  resolution 33 (pair206 χ h).1 (step1127 χ h) (by rfl)

private theorem step1129 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,81), (false,1), (true,3), (true,7), (true,41), (true,63)] :=
  resolution 35 (pair203 χ h).1 (step1128 χ h) (by rfl)

private theorem step1130 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,15), (false,6), (true,4), (true,14)] :=
  resolution 24 (pair55 χ h).1 (pair54 χ h).2 (by rfl)

private theorem step1131 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,23), (false,15), (false,6), (false,5), (true,4)] :=
  resolution 14 (step1130 χ h) (pair53 χ h).2 (by rfl)

private theorem step1132 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,23), (false,15), (false,6), (false,5)] :=
  resolution 4 (step1131 χ h) (pair7 χ h).2 (by rfl)

private theorem step1133 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,23), (false,15), (false,5), (true,3), (true,9)] :=
  resolution 6 (pair14 χ h).1 (step1132 χ h) (by rfl)

private theorem step1134 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,23), (false,15), (false,5), (false,1), (true,3)] :=
  resolution 9 (step1133 χ h) (pair15 χ h).2 (by rfl)

private theorem step1135 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,23), (false,15), (false,1), (true,3), (true,41), (true,77)] :=
  resolution 5 (pair245 χ h).1 (step1134 χ h) (by rfl)

private theorem step1136 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,50), (false,23), (false,15), (false,1), (true,3), (true,41)] :=
  resolution 77 (step1135 χ h) (pair229 χ h).2 (by rfl)

private theorem step1137 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,50), (false,15), (false,1), (true,3), (true,19), (true,27), (true,41)] :=
  resolution 23 (pair47 χ h).1 (step1136 χ h) (by rfl)

private theorem step1138 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,50), (false,15), (false,10), (false,1), (true,3), (true,27), (true,41)] :=
  resolution 19 (step1137 χ h) (pair48 χ h).2 (by rfl)

private theorem step1139 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,50), (false,15), (false,1), (true,3), (true,27), (true,41), (true,72)] :=
  resolution 10 (pair223 χ h).1 (step1138 χ h) (by rfl)

private theorem step1140 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,15), (false,1), (true,3), (true,27), (true,32), (true,41), (true,72)] :=
  resolution 50 (pair117 χ h).1 (step1139 χ h) (by rfl)

private theorem step1141 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,63), (false,15), (false,1), (true,3), (true,27), (true,41), (true,72)] :=
  resolution 32 (step1140 χ h) (pair207 χ h).2 (by rfl)

private theorem step1142 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,81), (false,63), (false,15), (false,1), (true,3), (true,27), (true,41)] :=
  resolution 72 (step1141 χ h) (pair186 χ h).2 (by rfl)

private theorem step1143 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,81), (false,15), (false,1), (true,3), (true,7), (true,27), (true,41)] :=
  resolution 63 (step1129 χ h) (step1142 χ h) (by rfl)

private theorem step1144 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,18), (false,14), (true,11), (true,12)] :=
  resolution 10 (pair19 χ h).1 (pair31 χ h).2 (by rfl)

private theorem step1145 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,18), (false,15), (false,14), (true,11)] :=
  resolution 12 (step1144 χ h) (pair30 χ h).2 (by rfl)

private theorem step1146 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,15), (false,14), (true,9), (true,11), (true,27)] :=
  resolution 18 (pair58 χ h).1 (step1145 χ h) (by rfl)

private theorem step1147 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,15), (true,4), (true,9), (true,11), (true,24), (true,27)] :=
  resolution 14 (pair55 χ h).1 (step1146 χ h) (by rfl)

private theorem step1148 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,21), (false,15), (false,1), (true,4), (true,9), (true,24), (true,27)] :=
  resolution 11 (step1147 χ h) (pair51 χ h).2 (by rfl)

private theorem step1149 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,15), (false,1), (true,4), (true,9), (true,24), (true,27)] :=
  resolution 21 (pair46 χ h).1 (step1148 χ h) (by rfl)

private theorem step1150 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,15), (false,6), (false,1), (true,4), (true,9), (true,27)] :=
  resolution 24 (step1149 χ h) (pair54 χ h).2 (by rfl)

private theorem step1151 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,15), (false,1), (true,3), (true,4), (true,9), (true,27)] :=
  resolution 6 (pair14 χ h).1 (step1150 χ h) (by rfl)

private theorem step1152 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,81), (false,45), (false,15), (false,1), (true,3), (true,4), (true,27)] :=
  resolution 9 (step1151 χ h) (pair250 χ h).2 (by rfl)

private theorem step1153 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,81), (false,15), (false,1), (true,3), (true,4), (true,27), (true,37), (true,41)] :=
  resolution 45 (pair95 χ h).1 (step1152 χ h) (by rfl)

private theorem step1154 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,81), (false,39), (false,38), (false,15), (false,1), (true,3), (true,4), (true,27), (true,41)] :=
  resolution 37 (step1153 χ h) (pair83 χ h).2 (by rfl)

private theorem step1155 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,81), (false,39), (false,15), (false,1), (true,3), (true,4), (true,27), (true,41), (true,44)] :=
  resolution 38 (pair93 χ h).1 (step1154 χ h) (by rfl)

private theorem step1156 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,81), (false,39), (false,15), (false,7), (false,1), (true,3), (true,4), (true,27), (true,41)] :=
  resolution 44 (step1155 χ h) (pair251 χ h).2 (by rfl)

private theorem step1157 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,81), (false,15), (false,7), (false,1), (true,3), (true,4), (true,27), (true,41), (true,75)] :=
  resolution 39 (pair242 χ h).1 (step1156 χ h) (by rfl)

private theorem step1158 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,81), (false,78), (false,15), (false,7), (false,1), (true,3), (true,4), (true,27), (true,41)] :=
  resolution 75 (step1157 χ h) (pair174 χ h).2 (by rfl)

private theorem step1159 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,81), (false,15), (false,7), (false,1), (true,3), (true,4), (true,27), (true,41)] :=
  resolution 78 (pair247 χ h).1 (step1158 χ h) (by rfl)

private theorem step1160 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,81), (false,15), (false,7), (false,1), (true,3), (true,27), (true,41)] :=
  resolution 4 (step1159 χ h) (pair12 χ h).2 (by rfl)

private theorem step1161 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,81), (false,15), (false,1), (true,3), (true,27), (true,41)] :=
  resolution 7 (step1143 χ h) (step1160 χ h) (by rfl)

private theorem step1162 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,81), (false,1), (true,3), (true,27), (true,41)] :=
  resolution 15 (pair62 χ h).1 (step1161 χ h) (by rfl)

private theorem step1163 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,34), (false,28), (true,4), (true,58)] :=
  resolution 31 (pair196 χ h).1 (pair76 χ h).2 (by rfl)

private theorem step1164 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,28), (true,4), (true,44), (true,54), (true,58)] :=
  resolution 34 (pair123 χ h).1 (step1163 χ h) (by rfl)

private theorem step1165 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,53), (false,35), (false,28), (true,4), (true,54), (true,58)] :=
  resolution 44 (step1164 χ h) (pair121 χ h).2 (by rfl)

private theorem step1166 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,35), (false,28), (true,4), (true,29), (true,41), (true,54), (true,58)] :=
  resolution 53 (pair125 χ h).1 (step1165 χ h) (by rfl)

private theorem step1167 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,28), (true,4), (true,29), (true,32), (true,41), (true,54), (true,58)] :=
  resolution 35 (pair77 χ h).1 (step1166 χ h) (by rfl)

private theorem step1168 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,57), (false,28), (false,1), (true,4), (true,32), (true,41), (true,54), (true,58)] :=
  resolution 29 (step1167 χ h) (pair195 χ h).2 (by rfl)

private theorem step1169 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,78), (false,68), (false,57), (false,28), (false,1), (true,4), (true,32), (true,41), (true,54)] :=
  resolution 58 (step1168 χ h) (pair183 χ h).2 (by rfl)

private theorem step1170 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,68), (false,57), (false,28), (false,1), (true,4), (true,32), (true,41), (true,54), (true,60), (true,69)] :=
  resolution 78 (pair182 χ h).1 (step1169 χ h) (by rfl)

private theorem step1171 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,81), (false,68), (false,57), (false,28), (false,1), (true,4), (true,32), (true,41), (true,54), (true,60)] :=
  resolution 69 (step1170 χ h) (pair190 χ h).2 (by rfl)

private theorem step1172 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,81), (false,68), (false,28), (false,1), (true,4), (true,32), (true,41), (true,54), (true,60), (true,63)] :=
  resolution 57 (pair142 χ h).1 (step1171 χ h) (by rfl)

private theorem step1173 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,81), (false,68), (false,33), (false,28), (false,6), (false,1), (true,4), (true,32), (true,41), (true,54), (true,63)] :=
  resolution 60 (step1172 χ h) (pair198 χ h).2 (by rfl)

private theorem step1174 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,81), (false,68), (false,59), (false,33), (false,28), (false,6), (false,5), (false,1), (true,4), (true,41), (true,54), (true,63)] :=
  resolution 32 (step1173 χ h) (pair197 χ h).2 (by rfl)

private theorem step1175 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,81), (false,68), (false,59), (false,33), (false,28), (false,6), (false,5), (false,1), (true,41), (true,54), (true,63)] :=
  resolution 4 (step1174 χ h) (pair7 χ h).2 (by rfl)

private theorem step1176 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,81), (false,68), (false,59), (false,33), (false,28), (false,5), (false,1), (true,3), (true,9), (true,41), (true,54), (true,63)] :=
  resolution 6 (pair14 χ h).1 (step1175 χ h) (by rfl)

private theorem step1177 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,81), (false,68), (false,59), (false,33), (false,28), (false,5), (false,1), (true,3), (true,41), (true,54), (true,63)] :=
  resolution 9 (step1176 χ h) (pair15 χ h).2 (by rfl)

private theorem step1178 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,81), (false,68), (false,59), (false,33), (false,28), (false,1), (true,3), (true,41), (true,54), (true,63), (true,77)] :=
  resolution 5 (pair245 χ h).1 (step1177 χ h) (by rfl)

private theorem step1179 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,81), (false,68), (false,59), (false,28), (false,1), (true,3), (true,41), (true,54), (true,63), (true,77)] :=
  resolution 33 (pair206 χ h).1 (step1178 χ h) (by rfl)

private theorem step1180 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,81), (false,68), (false,59), (false,28), (false,1), (true,3), (true,41), (true,54), (true,63)] :=
  resolution 77 (step1179 χ h) (pair181 χ h).2 (by rfl)

private theorem step1181 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,81), (false,68), (false,28), (false,1), (true,3), (true,41), (true,54), (true,55), (true,63)] :=
  resolution 59 (pair143 χ h).1 (step1180 χ h) (by rfl)

private theorem step1182 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,11), (false,10), (false,1), (true,3)] :=
  resolution 12 (step904 χ h) (pair19 χ h).2 (by rfl)

private theorem step1183 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,10), (false,1), (true,3), (true,41), (true,71)] :=
  resolution 11 (pair221 χ h).1 (step1182 χ h) (by rfl)

private theorem step1184 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,68), (false,65), (false,10), (false,1), (true,3), (true,41)] :=
  resolution 71 (step1183 χ h) (pair157 χ h).2 (by rfl)

private theorem step1185 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,68), (false,10), (false,1), (true,3), (true,41), (true,55), (true,75)] :=
  resolution 65 (pair179 χ h).1 (step1184 χ h) (by rfl)

private theorem step1186 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,44), (false,43), (true,37), (true,41)] :=
  resolution 45 (pair95 χ h).1 (pair91 χ h).2 (by rfl)

private theorem step1187 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,44), (true,37), (true,40), (true,41)] :=
  resolution 43 (pair92 χ h).1 (step1186 χ h) (by rfl)

private theorem step1188 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,64), (false,44), (false,10), (true,40), (true,41)] :=
  resolution 37 (step1187 χ h) (pair208 χ h).2 (by rfl)

private theorem step1189 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,44), (false,10), (true,40), (true,41), (true,55), (true,73)] :=
  resolution 64 (pair176 χ h).1 (step1188 χ h) (by rfl)

private theorem step1190 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,75), (false,74), (false,44), (false,10), (true,40), (true,41), (true,55)] :=
  resolution 73 (step1189 χ h) (pair163 χ h).2 (by rfl)

private theorem step1191 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,75), (false,44), (false,10), (true,40), (true,41), (true,55), (true,77), (true,80)] :=
  resolution 74 (pair173 χ h).1 (step1190 χ h) (by rfl)

private theorem step1192 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,75), (false,68), (false,59), (false,44), (false,10), (true,40), (true,41), (true,55), (true,80)] :=
  resolution 77 (step1191 χ h) (pair181 χ h).2 (by rfl)

private theorem step1193 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,75), (false,68), (false,44), (false,10), (true,5), (true,32), (true,40), (true,41), (true,55), (true,80)] :=
  resolution 59 (pair197 χ h).1 (step1192 χ h) (by rfl)

private theorem step1194 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,75), (false,68), (false,44), (false,10), (false,2), (false,1), (true,7), (true,32), (true,40), (true,41), (true,55), (true,80)] :=
  resolution 5 (step1193 χ h) (step924 χ h) (by rfl)

private theorem step1195 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,75), (false,68), (false,44), (false,10), (false,1), (true,7), (true,32), (true,40), (true,41), (true,55), (true,80)] :=
  resolution 2 (pair253 χ h).1 (step1194 χ h) (by rfl)

private theorem step1196 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,80), (false,68), (true,55), (true,57)] :=
  resolution 56 (pair131 χ h).1 (pair189 χ h).2 (by rfl)

private theorem step1197 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,80), (false,75), (false,68), (false,66), (true,55)] :=
  resolution 57 (step1196 χ h) (pair178 χ h).2 (by rfl)

private theorem step1198 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,80), (false,75), (false,68), (true,55), (true,69), (true,72)] :=
  resolution 66 (pair158 χ h).1 (step1197 χ h) (by rfl)

private theorem step1199 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,80), (false,75), (false,68), (false,67), (true,55), (true,72)] :=
  resolution 69 (step1198 χ h) (pair151 χ h).2 (by rfl)

private theorem step1200 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,80), (false,75), (false,68), (true,55), (true,72), (true,79)] :=
  resolution 67 (pair188 χ h).1 (step1199 χ h) (by rfl)

private theorem step1201 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,81), (false,80), (false,75), (false,68), (true,55), (true,72)] :=
  resolution 79 (step1200 χ h) (pair171 χ h).2 (by rfl)

private theorem step1202 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,81), (false,75), (false,68), (false,44), (false,10), (false,1), (true,7), (true,32), (true,40), (true,41), (true,55), (true,72)] :=
  resolution 80 (step1195 χ h) (step1201 χ h) (by rfl)

private theorem step1203 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,81), (false,75), (true,3), (true,30), (true,72)] :=
  resolution 57 (pair194 χ h).1 (step457 χ h) (by rfl)

private theorem step1204 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,81), (false,75), (false,29), (false,28), (true,3), (true,72)] :=
  resolution 30 (step1203 χ h) (pair67 χ h).2 (by rfl)

private theorem step1205 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,81), (false,75), (false,28), (true,3), (true,38), (true,47), (true,72)] :=
  resolution 29 (pair113 χ h).1 (step1204 χ h) (by rfl)

private theorem step1206 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,81), (false,75), (false,53), (false,50), (false,28), (true,3), (true,38), (true,72)] :=
  resolution 47 (step1205 χ h) (pair109 χ h).2 (by rfl)

private theorem step1207 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,81), (false,75), (false,50), (false,28), (true,3), (true,38), (true,52), (true,54), (true,72)] :=
  resolution 53 (pair107 χ h).1 (step1206 χ h) (by rfl)

private theorem step1208 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,81), (false,75), (false,50), (false,40), (false,28), (true,3), (true,38), (true,54), (true,72)] :=
  resolution 52 (step1207 χ h) (pair124 χ h).2 (by rfl)

private theorem step1209 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,81), (false,75), (false,68), (false,50), (false,44), (false,28), (false,10), (false,1), (true,3), (true,7), (true,32), (true,38), (true,41), (true,54), (true,55), (true,72)] :=
  resolution 40 (step1202 χ h) (step1208 χ h) (by rfl)

private theorem step1210 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,81), (false,75), (false,68), (false,50), (false,44), (false,28), (false,10), (false,4), (false,1), (true,3), (true,32), (true,38), (true,41), (true,54), (true,55), (true,72)] :=
  resolution 7 (step1209 χ h) (pair12 χ h).2 (by rfl)

private theorem step1211 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,81), (false,75), (false,68), (false,50), (false,44), (false,28), (false,10), (false,1), (true,3), (true,32), (true,38), (true,41), (true,54), (true,55), (true,72), (true,78)] :=
  resolution 4 (pair247 χ h).1 (step1210 χ h) (by rfl)

private theorem step1212 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,81), (false,75), (false,68), (false,50), (false,28), (false,10), (false,1), (true,3), (true,32), (true,38), (true,41), (true,54), (true,55), (true,72), (true,78)] :=
  resolution 44 (pair93 χ h).1 (step1211 χ h) (by rfl)

private theorem step1213 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,81), (false,75), (false,68), (false,50), (false,28), (false,10), (false,1), (true,3), (true,32), (true,41), (true,54), (true,55), (true,72), (true,78)] :=
  resolution 38 (step1212 χ h) (pair243 χ h).2 (by rfl)

private theorem step1214 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,81), (false,75), (false,68), (false,50), (false,28), (false,10), (false,1), (true,3), (true,32), (true,41), (true,54), (true,55), (true,72)] :=
  resolution 78 (step1213 χ h) (pair174 χ h).2 (by rfl)

private theorem step1215 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,81), (false,68), (false,50), (false,28), (false,10), (false,1), (true,3), (true,32), (true,41), (true,54), (true,55), (true,72)] :=
  resolution 75 (step1185 χ h) (step1214 χ h) (by rfl)

private theorem step1216 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,81), (false,68), (false,50), (false,28), (false,1), (true,3), (true,32), (true,41), (true,54), (true,55), (true,72)] :=
  resolution 10 (pair223 χ h).1 (step1215 χ h) (by rfl)

private theorem step1217 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,81), (false,68), (false,28), (false,1), (true,3), (true,32), (true,41), (true,54), (true,55), (true,72)] :=
  resolution 50 (pair117 χ h).1 (step1216 χ h) (by rfl)

private theorem step1218 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,81), (false,68), (false,63), (false,28), (false,1), (true,3), (true,41), (true,54), (true,55), (true,72)] :=
  resolution 32 (step1217 χ h) (pair207 χ h).2 (by rfl)

private theorem step1219 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,81), (false,68), (false,63), (false,28), (false,1), (true,3), (true,41), (true,54), (true,55)] :=
  resolution 72 (step1218 χ h) (pair186 χ h).2 (by rfl)

private theorem step1220 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,81), (false,68), (false,28), (false,1), (true,3), (true,41), (true,54), (true,55)] :=
  resolution 63 (step1181 χ h) (step1219 χ h) (by rfl)

private theorem step1221 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,81), (false,68), (false,1), (true,3), (true,41), (true,54), (true,55)] :=
  resolution 28 (pair127 χ h).1 (step1220 χ h) (by rfl)

private theorem step1222 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,81), (false,68), (false,27), (false,1), (true,3), (true,41), (true,55)] :=
  resolution 54 (step1221 χ h) (pair234 χ h).2 (by rfl)

private theorem step1223 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,81), (false,68), (false,27), (false,1), (true,3), (true,41)] :=
  resolution 55 (step1222 χ h) (pair191 χ h).2 (by rfl)

private theorem step1224 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,81), (false,27), (false,1), (true,3), (true,14), (true,41)] :=
  resolution 68 (pair213 χ h).1 (step1223 χ h) (by rfl)

private theorem step1225 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,81), (false,27), (false,1), (true,3), (true,41)] :=
  resolution 14 (step1224 χ h) (pair63 χ h).2 (by rfl)

private theorem step1226 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,81), (false,1), (true,3), (true,41)] :=
  resolution 27 (step1162 χ h) (step1225 χ h) (by rfl)

private theorem step1227 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,57), (false,1), (true,2), (true,56)] :=
  resolution 29 (pair193 χ h).1 (pair195 χ h).2 (by rfl)

private theorem step1228 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,1), (true,2), (true,55), (true,56)] :=
  resolution 57 (pair131 χ h).1 (step1227 χ h) (by rfl)

private theorem step1229 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,81), (false,68), (false,1), (true,2), (true,56)] :=
  resolution 55 (step1228 χ h) (pair191 χ h).2 (by rfl)

private theorem step1230 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,81), (false,80), (false,68), (false,1), (true,2)] :=
  resolution 56 (step1229 χ h) (pair189 χ h).2 (by rfl)

private theorem step1231 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,81), (false,80), (false,1), (true,2), (true,14), (true,41)] :=
  resolution 68 (pair213 χ h).1 (step1230 χ h) (by rfl)

private theorem step1232 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,25), (false,1), (true,4), (true,22)] :=
  resolution 13 (pair52 χ h).1 (pair60 χ h).2 (by rfl)

private theorem step1233 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,25), (false,24), (false,23), (false,1), (true,4)] :=
  resolution 22 (step1232 χ h) (pair39 χ h).2 (by rfl)

private theorem step1234 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,25), (false,23), (false,1), (true,4), (true,21), (true,27)] :=
  resolution 24 (pair46 χ h).1 (step1233 χ h) (by rfl)

private theorem step1235 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,23), (false,1), (true,4), (true,21), (true,26), (true,27)] :=
  resolution 25 (pair43 χ h).1 (step1234 χ h) (by rfl)

private theorem step1236 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,23), (false,20), (false,1), (true,4), (true,21), (true,27)] :=
  resolution 26 (step1235 χ h) (pair45 χ h).2 (by rfl)

private theorem step1237 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,23), (false,1), (true,4), (true,19), (true,21), (true,27)] :=
  resolution 20 (pair35 χ h).1 (step1236 χ h) (by rfl)

private theorem step1238 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,23), (false,11), (false,1), (true,4), (true,19), (true,27)] :=
  resolution 21 (step1237 χ h) (pair51 χ h).2 (by rfl)

private theorem step1239 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,23), (false,1), (true,4), (true,10), (true,12), (true,19), (true,27)] :=
  resolution 11 (pair19 χ h).1 (step1238 χ h) (by rfl)

private theorem step1240 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,66), (false,39), (false,23), (false,1), (true,4), (true,10), (true,19), (true,27)] :=
  resolution 12 (step1239 χ h) (pair210 χ h).2 (by rfl)

private theorem step1241 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,39), (false,23), (false,1), (true,4), (true,10), (true,19), (true,27), (true,38)] :=
  resolution 66 (pair211 χ h).1 (step1240 χ h) (by rfl)

private theorem step1242 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,39), (false,37), (false,23), (false,1), (true,4), (true,10), (true,19), (true,27)] :=
  resolution 38 (step1241 χ h) (pair83 χ h).2 (by rfl)

private theorem step1243 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,39), (false,23), (false,1), (true,4), (true,10), (true,19), (true,27), (true,41), (true,45)] :=
  resolution 37 (pair95 χ h).1 (step1242 χ h) (by rfl)

private theorem step1244 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,23), (false,1), (true,4), (true,10), (true,19), (true,27), (true,41), (true,42), (true,45)] :=
  resolution 39 (pair94 χ h).1 (step1243 χ h) (by rfl)

private theorem step1245 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,72), (false,23), (false,18), (false,1), (true,4), (true,10), (true,19), (true,27), (true,41), (true,42)] :=
  resolution 45 (step1244 χ h) (pair218 χ h).2 (by rfl)

private theorem step1246 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,23), (false,18), (false,1), (true,4), (true,10), (true,19), (true,27), (true,41), (true,42)] :=
  resolution 72 (pair223 χ h).1 (step1245 χ h) (by rfl)

private theorem step1247 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,23), (false,18), (false,14), (false,1), (true,4), (true,19), (true,27), (true,41), (true,42)] :=
  resolution 10 (step1246 χ h) (pair31 χ h).2 (by rfl)

private theorem step1248 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,23), (false,14), (false,1), (true,4), (true,9), (true,19), (true,27), (true,41), (true,42)] :=
  resolution 18 (pair58 χ h).1 (step1247 χ h) (by rfl)

private theorem step1249 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,23), (false,14), (false,6), (false,3), (false,1), (true,4), (true,19), (true,27), (true,41), (true,42)] :=
  resolution 9 (step1248 χ h) (pair14 χ h).2 (by rfl)

private theorem step1250 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,23), (false,14), (false,3), (false,1), (true,4), (true,5), (true,19), (true,27), (true,41), (true,42)] :=
  resolution 6 (pair7 χ h).1 (step1249 χ h) (by rfl)

private theorem step1251 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,23), (false,14), (false,3), (false,1), (true,4), (true,19), (true,27), (true,41), (true,42)] :=
  resolution 5 (step1250 χ h) (pair53 χ h).2 (by rfl)

private theorem step1252 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,14), (false,3), (false,1), (true,4), (true,19), (true,27), (true,41), (true,42)] :=
  resolution 23 (pair47 χ h).1 (step1251 χ h) (by rfl)

private theorem step1253 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,49), (false,40), (true,41), (true,51)] :=
  resolution 31 (pair119 χ h).1 (pair116 χ h).2 (by rfl)

private theorem step1254 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,40), (true,41), (true,50), (true,51)] :=
  resolution 49 (pair103 χ h).1 (step1253 χ h) (by rfl)

private theorem step1255 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,54), (false,48), (false,40), (true,41), (true,50)] :=
  resolution 51 (step1254 χ h) (pair110 χ h).2 (by rfl)

private theorem step1256 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,54), (false,40), (true,28), (true,38), (true,41), (true,50)] :=
  resolution 48 (pair115 χ h).1 (step1255 χ h) (by rfl)

private theorem step1257 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,54), (false,40), (false,39), (false,37), (true,28), (true,41), (true,50)] :=
  resolution 38 (step1256 χ h) (pair83 χ h).2 (by rfl)

private theorem step1258 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,54), (false,40), (false,39), (true,28), (true,41), (true,45), (true,50)] :=
  resolution 37 (pair95 χ h).1 (step1257 χ h) (by rfl)

private theorem step1259 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,54), (false,40), (true,28), (true,41), (true,42), (true,45), (true,50)] :=
  resolution 39 (pair94 χ h).1 (step1258 χ h) (by rfl)

private theorem step1260 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,54), (false,40), (false,36), (true,28), (true,41), (true,42), (true,50)] :=
  resolution 45 (step1259 χ h) (pair122 χ h).2 (by rfl)

private theorem step1261 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,40), (false,36), (true,28), (true,41), (true,42), (true,50)] :=
  resolution 54 (pair127 χ h).1 (step1260 χ h) (by rfl)

private theorem step1262 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,40), (false,36), (false,32), (true,41), (true,42), (true,50)] :=
  resolution 28 (step1261 χ h) (pair79 χ h).2 (by rfl)

private theorem step1263 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,40), (false,32), (true,9), (true,41), (true,42), (true,50), (true,63)] :=
  resolution 36 (pair202 χ h).1 (step1262 χ h) (by rfl)

private theorem step1264 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,40), (false,32), (false,6), (false,3), (true,41), (true,42), (true,50), (true,63)] :=
  resolution 9 (step1263 χ h) (pair14 χ h).2 (by rfl)

private theorem step1265 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,40), (false,32), (false,3), (true,4), (true,5), (true,41), (true,42), (true,50), (true,63)] :=
  resolution 6 (pair7 χ h).1 (step1264 χ h) (by rfl)

private theorem step1266 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,59), (false,40), (false,32), (false,3), (true,4), (true,41), (true,42), (true,50), (true,63)] :=
  resolution 5 (step1265 χ h) (pair197 χ h).2 (by rfl)

private theorem step1267 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,40), (false,32), (false,3), (true,4), (true,41), (true,42), (true,50), (true,55), (true,63)] :=
  resolution 59 (pair143 χ h).1 (step1266 χ h) (by rfl)

private theorem step1268 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,43), (false,40), (true,41), (true,45)] :=
  resolution 37 (pair95 χ h).1 (pair92 χ h).2 (by rfl)

private theorem step1269 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,40), (true,41), (true,44), (true,45)] :=
  resolution 43 (pair91 χ h).1 (step1268 χ h) (by rfl)

private theorem step1270 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,54), (false,40), (false,36), (true,41), (true,44)] :=
  resolution 45 (step1269 χ h) (pair122 χ h).2 (by rfl)

private theorem step1271 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,54), (false,40), (true,9), (true,41), (true,44), (true,63)] :=
  resolution 36 (pair202 χ h).1 (step1270 χ h) (by rfl)

private theorem step1272 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,54), (false,40), (false,6), (false,3), (true,41), (true,44), (true,63)] :=
  resolution 9 (step1271 χ h) (pair14 χ h).2 (by rfl)

private theorem step1273 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,54), (false,40), (false,3), (true,4), (true,5), (true,41), (true,44), (true,63)] :=
  resolution 6 (pair7 χ h).1 (step1272 χ h) (by rfl)

private theorem step1274 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,81), (false,78), (false,54), (false,40), (false,32), (false,3), (true,4), (true,41), (true,44), (true,63), (true,68), (true,79)] :=
  resolution 5 (step1273 χ h) (step361 χ h) (by rfl)

private theorem step1275 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,81), (false,69), (true,66), (true,75)] :=
  resolution 57 (pair178 χ h).1 (pair190 χ h).2 (by rfl)

private theorem step1276 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,81), (false,72), (false,69), (true,75)] :=
  resolution 66 (step1275 χ h) (pair158 χ h).2 (by rfl)

private theorem step1277 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,81), (false,72), (true,67), (true,68), (true,75)] :=
  resolution 69 (pair151 χ h).1 (step1276 χ h) (by rfl)

private theorem step1278 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,81), (false,72), (false,40), (false,13), (true,68), (true,75)] :=
  resolution 67 (step1277 χ h) (pair212 χ h).2 (by rfl)

private theorem step1279 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,81), (false,72), (false,40), (true,10), (true,16), (true,68), (true,75)] :=
  resolution 13 (pair28 χ h).1 (step1278 χ h) (by rfl)

private theorem step1280 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,81), (false,72), (false,44), (false,40), (true,10), (true,68), (true,75)] :=
  resolution 16 (step1279 χ h) (pair219 χ h).2 (by rfl)

private theorem step1281 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,81), (false,78), (false,72), (false,54), (false,40), (false,32), (false,3), (true,4), (true,10), (true,41), (true,63), (true,68), (true,75), (true,79)] :=
  resolution 44 (step1274 χ h) (step1280 χ h) (by rfl)

private theorem step1282 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,81), (false,78), (false,72), (false,40), (false,32), (false,3), (true,4), (true,10), (true,28), (true,41), (true,63), (true,68), (true,75), (true,79)] :=
  resolution 54 (pair127 χ h).1 (step1281 χ h) (by rfl)

private theorem step1283 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,81), (false,78), (false,72), (false,55), (false,40), (false,32), (false,3), (false,1), (true,4), (true,10), (true,41), (true,63), (true,68), (true,75), (true,79)] :=
  resolution 28 (step1282 χ h) (pair192 χ h).2 (by rfl)

private theorem step1284 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,81), (false,78), (false,72), (false,55), (false,40), (false,32), (false,3), (false,1), (true,4), (true,10), (true,41), (true,63), (true,75), (true,79)] :=
  resolution 68 (step1283 χ h) (pair191 χ h).2 (by rfl)

private theorem step1285 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,81), (false,78), (false,72), (false,40), (false,32), (false,3), (false,1), (true,4), (true,10), (true,41), (true,42), (true,50), (true,63), (true,75), (true,79)] :=
  resolution 55 (step1267 χ h) (step1284 χ h) (by rfl)

private theorem step1286 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,81), (false,78), (false,72), (false,40), (false,3), (false,1), (true,4), (true,10), (true,41), (true,42), (true,50), (true,63), (true,75), (true,79)] :=
  resolution 32 (pair117 χ h).1 (step1285 χ h) (by rfl)

private theorem step1287 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,81), (false,78), (false,72), (false,40), (false,19), (false,3), (false,1), (true,4), (true,10), (true,41), (true,42), (true,63), (true,75), (true,79)] :=
  resolution 50 (step1286 χ h) (pair239 χ h).2 (by rfl)

private theorem step1288 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,81), (false,78), (false,72), (false,40), (false,19), (false,3), (false,1), (true,4), (true,10), (true,41), (true,42), (true,75), (true,79)] :=
  resolution 63 (step1287 χ h) (pair186 χ h).2 (by rfl)

private theorem step1289 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,81), (false,78), (false,40), (false,19), (false,3), (false,1), (true,4), (true,10), (true,41), (true,42), (true,75), (true,79)] :=
  resolution 72 (pair223 χ h).1 (step1288 χ h) (by rfl)

private theorem step1290 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,81), (false,78), (false,40), (false,19), (false,3), (false,1), (true,4), (true,41), (true,42), (true,75), (true,79)] :=
  resolution 10 (step1289 χ h) (pair48 χ h).2 (by rfl)

private theorem step1291 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,81), (false,78), (false,40), (false,14), (false,3), (false,1), (true,4), (true,27), (true,41), (true,42), (true,75), (true,79)] :=
  resolution 19 (step1252 χ h) (step1290 χ h) (by rfl)

private theorem step1292 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,81), (false,78), (false,40), (false,14), (false,3), (false,1), (true,4), (true,41), (true,42), (true,75), (true,79)] :=
  resolution 27 (step1291 χ h) (pair63 χ h).2 (by rfl)

private theorem step1293 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,81), (false,80), (false,78), (false,40), (false,3), (false,1), (true,2), (true,4), (true,41), (true,42), (true,75), (true,79)] :=
  resolution 14 (step1231 χ h) (step1292 χ h) (by rfl)

private theorem step1294 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,81), (false,80), (false,78), (false,40), (false,3), (false,1), (true,2), (true,4), (true,41), (true,42), (true,79)] :=
  resolution 75 (step1293 χ h) (pair174 χ h).2 (by rfl)

private theorem step1295 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,81), (false,80), (false,40), (false,3), (false,1), (true,2), (true,4), (true,41), (true,42), (true,79)] :=
  resolution 78 (pair247 χ h).1 (step1294 χ h) (by rfl)

private theorem step1296 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,54), (false,50), (true,47), (true,48)] :=
  resolution 46 (pair99 χ h).1 (pair111 χ h).2 (by rfl)

private theorem step1297 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,54), (false,53), (false,50), (true,48)] :=
  resolution 47 (step1296 χ h) (pair109 χ h).2 (by rfl)

private theorem step1298 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,54), (false,53), (true,32), (true,41), (true,48)] :=
  resolution 50 (pair117 χ h).1 (step1297 χ h) (by rfl)

private theorem step1299 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,59), (false,54), (false,53), (false,5), (true,41), (true,48)] :=
  resolution 32 (step1298 χ h) (pair197 χ h).2 (by rfl)

private theorem step1300 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,59), (false,54), (false,5), (true,29), (true,41), (true,48)] :=
  resolution 53 (pair125 χ h).1 (step1299 χ h) (by rfl)

private theorem step1301 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,59), (false,54), (false,38), (false,28), (false,5), (true,29), (true,41)] :=
  resolution 48 (step1300 χ h) (pair115 χ h).2 (by rfl)

private theorem step1302 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,59), (false,54), (false,38), (false,5), (true,29), (true,30), (true,41)] :=
  resolution 28 (pair67 χ h).1 (step1301 χ h) (by rfl)

private theorem step1303 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,59), (false,57), (false,54), (false,38), (false,5), (false,1), (true,30), (true,41)] :=
  resolution 29 (step1302 χ h) (pair195 χ h).2 (by rfl)

private theorem step1304 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,59), (false,57), (false,38), (false,5), (false,1), (true,30), (true,41), (true,42)] :=
  resolution 54 (pair126 χ h).1 (step1303 χ h) (by rfl)

private theorem step1305 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,59), (false,57), (false,38), (false,5), (false,3), (false,1), (true,41), (true,42)] :=
  resolution 30 (step1304 χ h) (pair194 χ h).2 (by rfl)

private theorem step1306 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,57), (false,38), (false,5), (false,3), (false,1), (true,41), (true,42), (true,68), (true,77)] :=
  resolution 59 (pair181 χ h).1 (step1305 χ h) (by rfl)

private theorem step1307 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,72), (false,64), (false,57), (false,38), (false,5), (false,3), (false,1), (true,41), (true,42), (true,77)] :=
  resolution 68 (step1306 χ h) (pair159 χ h).2 (by rfl)

private theorem step1308 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,64), (false,57), (false,38), (false,5), (false,3), (false,1), (true,41), (true,42), (true,70), (true,71), (true,77)] :=
  resolution 72 (pair155 χ h).1 (step1307 χ h) (by rfl)

private theorem step1309 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,81), (false,64), (false,61), (false,57), (false,38), (false,5), (false,3), (false,1), (true,41), (true,42), (true,70), (true,77)] :=
  resolution 71 (step1308 χ h) (pair187 χ h).2 (by rfl)

private theorem step1310 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,81), (false,64), (false,57), (false,38), (false,5), (false,3), (false,1), (true,41), (true,42), (true,70), (true,77), (true,79)] :=
  resolution 61 (pair184 χ h).1 (step1309 χ h) (by rfl)

private theorem step1311 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,81), (false,67), (false,64), (false,57), (false,38), (false,5), (false,3), (false,1), (true,41), (true,42), (true,77), (true,79)] :=
  resolution 70 (step1310 χ h) (pair156 χ h).2 (by rfl)

private theorem step1312 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,81), (false,64), (false,57), (false,38), (false,5), (false,3), (false,1), (true,41), (true,42), (true,55), (true,77), (true,79)] :=
  resolution 67 (pair188 χ h).1 (step1311 χ h) (by rfl)

private theorem step1313 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,81), (false,64), (false,38), (false,5), (false,3), (false,1), (true,41), (true,42), (true,55), (true,66), (true,75), (true,77), (true,79)] :=
  resolution 57 (pair178 χ h).1 (step1312 χ h) (by rfl)

private theorem step1314 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,81), (false,65), (false,64), (false,38), (false,5), (false,3), (false,1), (true,41), (true,42), (true,55), (true,75), (true,77), (true,79)] :=
  resolution 66 (step1313 χ h) (pair147 χ h).2 (by rfl)

private theorem step1315 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,81), (false,64), (false,38), (false,5), (false,3), (false,1), (true,41), (true,42), (true,55), (true,75), (true,77), (true,79)] :=
  resolution 65 (pair179 χ h).1 (step1314 χ h) (by rfl)

private theorem step1316 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,81), (false,73), (false,64), (false,38), (false,5), (false,3), (false,1), (true,41), (true,42), (true,75), (true,77), (true,79)] :=
  resolution 55 (step1315 χ h) (pair176 χ h).2 (by rfl)

private theorem step1317 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,81), (false,73), (false,38), (false,5), (false,3), (false,1), (true,10), (true,37), (true,41), (true,42), (true,75), (true,77), (true,79)] :=
  resolution 64 (pair208 χ h).1 (step1316 χ h) (by rfl)

private theorem step1318 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,54), (false,53), (false,5), (true,41), (true,48), (true,55), (true,63)] :=
  resolution 59 (pair143 χ h).1 (step1299 χ h) (by rfl)

private theorem step1319 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,54), (false,53), (false,28), (false,5), (false,1), (true,41), (true,48), (true,63)] :=
  resolution 55 (step1318 χ h) (pair192 χ h).2 (by rfl)

private theorem step1320 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,54), (false,28), (false,5), (false,1), (true,29), (true,41), (true,48), (true,63)] :=
  resolution 53 (pair125 χ h).1 (step1319 χ h) (by rfl)

private theorem step1321 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,54), (false,38), (false,28), (false,5), (false,1), (true,29), (true,41), (true,63)] :=
  resolution 48 (step1320 χ h) (pair115 χ h).2 (by rfl)

private theorem step1322 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,54), (false,38), (false,5), (false,1), (true,29), (true,30), (true,41), (true,63)] :=
  resolution 28 (pair67 χ h).1 (step1321 χ h) (by rfl)

private theorem step1323 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,57), (false,54), (false,38), (false,5), (false,1), (true,30), (true,41), (true,63)] :=
  resolution 29 (step1322 χ h) (pair195 χ h).2 (by rfl)

private theorem step1324 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,57), (false,38), (false,5), (false,1), (true,30), (true,41), (true,42), (true,63)] :=
  resolution 54 (pair126 χ h).1 (step1323 χ h) (by rfl)

private theorem step1325 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,57), (false,38), (false,5), (false,3), (false,1), (true,41), (true,42), (true,63)] :=
  resolution 30 (step1324 χ h) (pair194 χ h).2 (by rfl)

private theorem step1326 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,81), (false,72), (false,57), (false,38), (false,5), (false,3), (false,1), (true,41), (true,42)] :=
  resolution 63 (step1325 χ h) (pair186 χ h).2 (by rfl)

private theorem step1327 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,81), (false,57), (false,38), (false,5), (false,3), (false,1), (true,41), (true,42), (true,66), (true,69)] :=
  resolution 72 (pair158 χ h).1 (step1326 χ h) (by rfl)

private theorem step1328 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,81), (false,57), (false,38), (false,5), (false,3), (false,1), (true,41), (true,42), (true,66)] :=
  resolution 69 (step1327 χ h) (pair190 χ h).2 (by rfl)

private theorem step1329 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,81), (false,38), (false,5), (false,3), (false,1), (true,41), (true,42), (true,66), (true,75)] :=
  resolution 57 (pair178 χ h).1 (step1328 χ h) (by rfl)

private theorem step1330 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,81), (false,38), (false,10), (false,5), (false,3), (false,1), (true,41), (true,42), (true,75)] :=
  resolution 66 (step1329 χ h) (pair211 χ h).2 (by rfl)

private theorem step1331 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,81), (false,73), (false,38), (false,5), (false,3), (false,1), (true,37), (true,41), (true,42), (true,75), (true,77), (true,79)] :=
  resolution 10 (step1317 χ h) (step1330 χ h) (by rfl)

private theorem step1332 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,81), (false,73), (false,5), (false,3), (false,1), (true,37), (true,41), (true,42), (true,44), (true,75), (true,77), (true,79)] :=
  resolution 38 (pair93 χ h).1 (step1331 χ h) (by rfl)

private theorem step1333 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,81), (false,73), (false,45), (false,43), (false,5), (false,3), (false,1), (true,37), (true,41), (true,42), (true,75), (true,77), (true,79)] :=
  resolution 44 (step1332 χ h) (pair91 χ h).2 (by rfl)

private theorem step1334 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,81), (false,73), (false,45), (false,5), (false,3), (false,1), (true,7), (true,37), (true,41), (true,42), (true,75), (true,77), (true,79)] :=
  resolution 43 (pair248 χ h).1 (step1333 χ h) (by rfl)

private theorem step1335 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,81), (false,73), (false,45), (false,3), (false,1), (true,7), (true,37), (true,41), (true,42), (true,75), (true,77), (true,79)] :=
  resolution 5 (pair245 χ h).1 (step1334 χ h) (by rfl)

private theorem step1336 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,81), (false,73), (false,3), (false,1), (true,7), (true,37), (true,41), (true,42), (true,75), (true,77), (true,79)] :=
  resolution 45 (pair95 χ h).1 (step1335 χ h) (by rfl)

private theorem step1337 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,81), (false,73), (false,3), (false,1), (true,7), (true,41), (true,42), (true,75), (true,77), (true,79)] :=
  resolution 37 (step1336 χ h) (pair240 χ h).2 (by rfl)

private theorem step1338 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,81), (false,78), (false,73), (false,3), (false,1), (true,7), (true,41), (true,42), (true,77), (true,79)] :=
  resolution 75 (step1337 χ h) (pair174 χ h).2 (by rfl)

private theorem step1339 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,81), (false,73), (false,3), (false,1), (true,7), (true,41), (true,42), (true,76), (true,77), (true,79)] :=
  resolution 78 (pair167 χ h).1 (step1338 χ h) (by rfl)

private theorem step1340 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,81), (false,73), (false,3), (false,1), (true,7), (true,41), (true,42), (true,76), (true,79)] :=
  resolution 77 (step1339 χ h) (pair175 χ h).2 (by rfl)

private theorem step1341 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,81), (false,3), (false,1), (true,7), (true,41), (true,42), (true,76), (true,79)] :=
  resolution 73 (pair172 χ h).1 (step1340 χ h) (by rfl)

private theorem step1342 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,81), (false,40), (false,4), (false,3), (false,1), (true,7), (true,41), (true,42), (true,79)] :=
  resolution 76 (step1341 χ h) (pair244 χ h).2 (by rfl)

private theorem step1343 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,81), (false,40), (false,4), (false,3), (false,1), (true,41), (true,42), (true,79)] :=
  resolution 7 (step1342 χ h) (pair12 χ h).2 (by rfl)

private theorem step1344 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,81), (false,80), (false,40), (false,3), (false,1), (true,2), (true,41), (true,42), (true,79)] :=
  resolution 4 (step1295 χ h) (step1343 χ h) (by rfl)

private theorem step1345 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,81), (false,80), (false,3), (false,1), (true,2), (true,41), (true,42), (true,79)] :=
  resolution 40 (pair87 χ h).1 (step1344 χ h) (by rfl)

private theorem step1346 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,81), (false,80), (false,3), (false,1), (true,2), (true,41), (true,79)] :=
  resolution 42 (step1345 χ h) (pair254 χ h).2 (by rfl)

private theorem step1347 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,81), (false,80), (false,3), (false,1), (true,2), (true,41)] :=
  resolution 79 (step1346 χ h) (pair171 χ h).2 (by rfl)

private theorem step1348 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,81), (false,3), (false,1), (true,2), (true,41)] :=
  resolution 80 (pair253 χ h).1 (step1347 χ h) (by rfl)

private theorem step1349 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,81), (false,3), (false,1), (true,41)] :=
  resolution 2 (step1348 χ h) (pair3 χ h).2 (by rfl)

private theorem step1350 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,81), (false,1), (true,41)] :=
  resolution 3 (step1226 χ h) (step1349 χ h) (by rfl)

private theorem step1351 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,1), (true,41)] :=
  resolution 81 (step1082 χ h) (step1350 χ h) (by rfl)

private theorem step1352 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,18), (false,15), (false,11), (false,1), (true,3)] :=
  resolution 12 (step904 χ h) (pair30 χ h).2 (by rfl)

private theorem step1353 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,18), (false,15), (false,1), (true,3), (true,14), (true,17)] :=
  resolution 11 (pair29 χ h).1 (step1352 χ h) (by rfl)

private theorem step1354 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,18), (false,16), (false,15), (false,1), (true,3), (true,14)] :=
  resolution 17 (step1353 χ h) (pair27 χ h).2 (by rfl)

private theorem step1355 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,18), (false,15), (false,1), (true,3), (true,10), (true,13), (true,14)] :=
  resolution 16 (pair28 χ h).1 (step1354 χ h) (by rfl)

private theorem step1356 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,18), (false,1), (true,3), (true,10), (true,13), (true,14)] :=
  resolution 15 (pair23 χ h).1 (step1355 χ h) (by rfl)

private theorem step1357 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,18), (false,1), (true,3), (true,10), (true,27)] :=
  resolution 15 (pair62 χ h).1 (step906 χ h) (by rfl)

private theorem step1358 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,63), (false,1), (true,4), (true,60)] :=
  resolution 32 (pair199 χ h).1 (pair207 χ h).2 (by rfl)

private theorem step1359 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,63), (false,57), (false,1), (true,4)] :=
  resolution 60 (step1358 χ h) (pair142 χ h).2 (by rfl)

private theorem step1360 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,57), (false,1), (true,4), (true,72), (true,81)] :=
  resolution 63 (pair186 χ h).1 (step1359 χ h) (by rfl)

private theorem step1361 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,57), (false,42), (false,12), (false,1), (true,4), (true,81)] :=
  resolution 72 (step1360 χ h) (pair222 χ h).2 (by rfl)

private theorem step1362 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,57), (false,42), (false,1), (true,3), (true,4), (true,21), (true,81)] :=
  resolution 12 (pair50 χ h).1 (step1361 χ h) (by rfl)

private theorem step1363 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,57), (false,42), (false,27), (false,24), (false,1), (true,3), (true,4), (true,81)] :=
  resolution 21 (step1362 χ h) (pair46 χ h).2 (by rfl)

private theorem step1364 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,57), (false,42), (false,24), (false,18), (false,1), (true,3), (true,4), (true,10), (true,81)] :=
  resolution 27 (step1357 χ h) (step1363 χ h) (by rfl)

private theorem step1365 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,42), (false,24), (false,18), (false,1), (true,3), (true,4), (true,10), (true,69), (true,81)] :=
  resolution 57 (pair190 χ h).1 (step1364 χ h) (by rfl)

private theorem step1366 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,42), (false,41), (false,24), (false,18), (false,13), (false,1), (true,3), (true,4), (true,10), (true,81)] :=
  resolution 69 (step1365 χ h) (pair215 χ h).2 (by rfl)

private theorem step1367 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,42), (false,41), (false,24), (false,18), (false,1), (true,3), (true,4), (true,10), (true,14), (true,81)] :=
  resolution 13 (step1356 χ h) (step1366 χ h) (by rfl)

private theorem step1368 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,42), (false,41), (false,18), (false,1), (true,3), (true,4), (true,10), (true,14), (true,81)] :=
  resolution 24 (pair55 χ h).1 (step1367 χ h) (by rfl)

private theorem step1369 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,42), (false,41), (false,1), (true,3), (true,4), (true,10), (true,14), (true,81)] :=
  resolution 18 (pair31 χ h).1 (step1368 χ h) (by rfl)

private theorem step1370 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,80), (false,68), (true,59), (true,62)] :=
  resolution 56 (pair141 χ h).1 (pair189 χ h).2 (by rfl)

private theorem step1371 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,80), (false,71), (false,68), (true,59)] :=
  resolution 62 (step1370 χ h) (pair185 χ h).2 (by rfl)

private theorem step1372 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,71), (false,68), (true,59), (true,79), (true,81)] :=
  resolution 80 (pair171 χ h).1 (step1371 χ h) (by rfl)

private theorem step1373 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,71), (false,68), (false,67), (false,55), (true,59), (true,81)] :=
  resolution 79 (step1372 χ h) (pair188 χ h).2 (by rfl)

private theorem step1374 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,71), (false,68), (false,67), (false,63), (false,55), (true,81)] :=
  resolution 59 (step1373 χ h) (pair143 χ h).2 (by rfl)

private theorem step1375 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,71), (false,68), (false,67), (false,55), (true,72), (true,81)] :=
  resolution 63 (pair186 χ h).1 (step1374 χ h) (by rfl)

private theorem step1376 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,71), (false,67), (false,55), (true,64), (true,72), (true,81)] :=
  resolution 68 (pair159 χ h).1 (step1375 χ h) (by rfl)

private theorem step1377 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,71), (false,70), (false,67), (false,55), (true,64), (true,81)] :=
  resolution 72 (step1376 χ h) (pair155 χ h).2 (by rfl)

private theorem step1378 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,70), (false,67), (false,55), (true,61), (true,64), (true,81)] :=
  resolution 71 (pair187 χ h).1 (step1377 χ h) (by rfl)

private theorem step1379 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,70), (false,67), (true,58), (true,61), (true,64), (true,81)] :=
  resolution 55 (pair140 χ h).1 (step1378 χ h) (by rfl)

private theorem step1380 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,70), (false,67), (false,31), (false,1), (true,58), (true,64), (true,81)] :=
  resolution 61 (step1379 χ h) (pair204 χ h).2 (by rfl)

private theorem step1381 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,70), (false,67), (false,1), (true,4), (true,58), (true,64), (true,81)] :=
  resolution 31 (pair196 χ h).1 (step1380 χ h) (by rfl)

private theorem step1382 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,76), (false,70), (false,67), (false,1), (true,4), (true,64), (true,81)] :=
  resolution 58 (step1381 χ h) (pair180 χ h).2 (by rfl)

private theorem step1383 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,76), (false,70), (false,67), (false,1), (true,4), (true,81)] :=
  resolution 64 (step1382 χ h) (pair156 χ h).2 (by rfl)

private theorem step1384 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,76), (false,70), (false,1), (true,4), (true,13), (true,40), (true,81)] :=
  resolution 67 (pair212 χ h).1 (step1383 χ h) (by rfl)

private theorem step1385 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,76), (false,70), (false,15), (false,14), (false,1), (true,4), (true,40), (true,81)] :=
  resolution 13 (step1384 χ h) (pair23 χ h).2 (by rfl)

private theorem step1386 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,76), (false,70), (false,14), (false,1), (true,3), (true,4), (true,27), (true,40), (true,81)] :=
  resolution 15 (pair62 χ h).1 (step1385 χ h) (by rfl)

private theorem step1387 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,76), (false,70), (false,14), (false,1), (true,3), (true,4), (true,40), (true,81)] :=
  resolution 27 (step1386 χ h) (pair63 χ h).2 (by rfl)

private theorem step1388 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,76), (false,70), (false,42), (false,41), (false,1), (true,3), (true,4), (true,10), (true,40), (true,81)] :=
  resolution 14 (step1369 χ h) (step1387 χ h) (by rfl)

private theorem step1389 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,76), (false,42), (false,41), (false,1), (true,3), (true,4), (true,10), (true,40), (true,81)] :=
  resolution 70 (pair220 χ h).1 (step1388 χ h) (by rfl)

private theorem step1390 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,13), (false,1), (true,7), (true,16)] :=
  resolution 25 (pair56 χ h).1 (pair60 χ h).2 (by rfl)

private theorem step1391 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,27), (false,17), (false,13), (false,1), (true,16)] :=
  resolution 7 (step1390 χ h) (pair59 χ h).2 (by rfl)

private theorem step1392 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,27), (false,13), (false,1), (true,11), (true,14), (true,16)] :=
  resolution 17 (pair29 χ h).1 (step1391 χ h) (by rfl)

private theorem step1393 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,27), (false,13), (false,12), (false,10), (false,1), (true,14), (true,16)] :=
  resolution 11 (step1392 χ h) (pair19 χ h).2 (by rfl)

private theorem step1394 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,27), (false,13), (false,10), (false,1), (true,3), (true,14), (true,16), (true,21)] :=
  resolution 12 (pair50 χ h).1 (step1393 χ h) (by rfl)

private theorem step1395 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,27), (false,24), (false,13), (false,10), (false,1), (true,3), (true,14), (true,16)] :=
  resolution 21 (step1394 χ h) (pair46 χ h).2 (by rfl)

private theorem step1396 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,27), (false,13), (false,10), (false,1), (true,3), (true,4), (true,14), (true,16)] :=
  resolution 24 (pair55 χ h).1 (step1395 χ h) (by rfl)

private theorem step1397 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,27), (false,13), (false,10), (false,1), (true,3), (true,4), (true,14)] :=
  resolution 16 (step1396 χ h) (pair28 χ h).2 (by rfl)

private theorem step1398 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,27), (false,10), (false,1), (true,3), (true,4), (true,14), (true,15)] :=
  resolution 13 (pair23 χ h).1 (step1397 χ h) (by rfl)

private theorem step1399 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,27), (false,10), (false,1), (true,3), (true,4), (true,15)] :=
  resolution 14 (step1398 χ h) (pair63 χ h).2 (by rfl)

private theorem step1400 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,10), (false,1), (true,3), (true,4), (true,15)] :=
  resolution 27 (pair62 χ h).1 (step1399 χ h) (by rfl)

private theorem step1401 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,69), (false,42), (false,10), (false,1), (true,3), (true,4)] :=
  resolution 15 (step1400 χ h) (pair214 χ h).2 (by rfl)

private theorem step1402 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,42), (false,10), (false,1), (true,3), (true,4), (true,57), (true,81)] :=
  resolution 69 (pair190 χ h).1 (step1401 χ h) (by rfl)

private theorem step1403 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,63), (false,60), (false,42), (false,10), (false,1), (true,3), (true,4), (true,81)] :=
  resolution 57 (step1402 χ h) (pair142 χ h).2 (by rfl)

private theorem step1404 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,63), (false,42), (false,10), (false,1), (true,3), (true,4), (true,32), (true,81)] :=
  resolution 60 (pair199 χ h).1 (step1403 χ h) (by rfl)

private theorem step1405 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,63), (false,42), (false,10), (false,1), (true,3), (true,4), (true,81)] :=
  resolution 32 (step1404 χ h) (pair207 χ h).2 (by rfl)

private theorem step1406 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,42), (false,10), (false,1), (true,3), (true,4), (true,72), (true,81)] :=
  resolution 63 (pair186 χ h).1 (step1405 χ h) (by rfl)

private theorem step1407 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,42), (false,41), (false,10), (false,1), (true,3), (true,4), (true,81)] :=
  resolution 72 (step1406 χ h) (pair223 χ h).2 (by rfl)

private theorem step1408 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,76), (false,42), (false,41), (false,1), (true,3), (true,4), (true,40), (true,81)] :=
  resolution 10 (step1389 χ h) (step1407 χ h) (by rfl)

private theorem step1409 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,42), (false,41), (false,1), (true,3), (true,4), (true,40), (true,81)] :=
  resolution 76 (pair244 χ h).1 (step1408 χ h) (by rfl)

private theorem step1410 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,13), (false,1), (true,19), (true,22)] :=
  resolution 25 (pair44 χ h).1 (pair60 χ h).2 (by rfl)

private theorem step1411 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,27), (false,23), (false,13), (false,1), (true,22)] :=
  resolution 19 (step1410 χ h) (pair47 χ h).2 (by rfl)

private theorem step1412 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,27), (false,13), (false,1), (true,5), (true,14), (true,22)] :=
  resolution 23 (pair53 χ h).1 (step1411 χ h) (by rfl)

private theorem step1413 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,27), (false,13), (false,6), (false,4), (false,1), (true,14), (true,22)] :=
  resolution 5 (step1412 χ h) (pair7 χ h).2 (by rfl)

private theorem step1414 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,27), (false,13), (false,4), (false,1), (true,3), (true,9), (true,14), (true,22)] :=
  resolution 6 (pair14 χ h).1 (step1413 χ h) (by rfl)

private theorem step1415 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,27), (false,18), (false,13), (false,4), (false,1), (true,3), (true,14), (true,22)] :=
  resolution 9 (step1414 χ h) (pair58 χ h).2 (by rfl)

private theorem step1416 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,27), (false,18), (false,13), (false,4), (false,1), (true,3), (true,14)] :=
  resolution 22 (step1415 χ h) (pair52 χ h).2 (by rfl)

private theorem step1417 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,27), (false,13), (false,4), (false,1), (true,3), (true,10), (true,14)] :=
  resolution 18 (pair31 χ h).1 (step1416 χ h) (by rfl)

private theorem step1418 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,27), (false,4), (false,1), (true,3), (true,10), (true,14), (true,15)] :=
  resolution 13 (pair23 χ h).1 (step1417 χ h) (by rfl)

private theorem step1419 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,27), (false,4), (false,1), (true,3), (true,10), (true,15)] :=
  resolution 14 (step1418 χ h) (pair63 χ h).2 (by rfl)

private theorem step1420 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,4), (false,1), (true,3), (true,10), (true,15)] :=
  resolution 27 (pair62 χ h).1 (step1419 χ h) (by rfl)

private theorem step1421 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,69), (false,42), (false,4), (false,1), (true,3), (true,10)] :=
  resolution 15 (step1420 χ h) (pair214 χ h).2 (by rfl)

private theorem step1422 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,42), (false,4), (false,1), (true,3), (true,10), (true,57), (true,81)] :=
  resolution 69 (pair190 χ h).1 (step1421 χ h) (by rfl)

private theorem step1423 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,75), (false,66), (false,42), (false,4), (false,1), (true,3), (true,10), (true,81)] :=
  resolution 57 (step1422 χ h) (pair178 χ h).2 (by rfl)

private theorem step1424 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,75), (false,42), (false,4), (false,1), (true,3), (true,10), (true,38), (true,81)] :=
  resolution 66 (pair211 χ h).1 (step1423 χ h) (by rfl)

private theorem step1429 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,75), (false,68), (true,55), (true,72), (true,79), (true,81)] :=
  resolution 80 (pair171 χ h).1 (step1200 χ h) (by rfl)

private theorem step1430 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,76), (false,75), (false,73), (false,68), (true,55), (true,72), (true,81)] :=
  resolution 79 (step1429 χ h) (pair172 χ h).2 (by rfl)

private theorem step1431 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,76), (false,75), (false,68), (true,55), (true,72), (true,77), (true,81)] :=
  resolution 73 (pair175 χ h).1 (step1430 χ h) (by rfl)

private theorem step1432 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,75), (false,68), (true,55), (true,72), (true,77), (true,78), (true,81)] :=
  resolution 76 (pair167 χ h).1 (step1431 χ h) (by rfl)

private theorem step1433 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,75), (false,68), (false,59), (true,55), (true,72), (true,78), (true,81)] :=
  resolution 77 (step1432 χ h) (pair181 χ h).2 (by rfl)

private theorem step1434 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,75), (false,59), (true,55), (true,72), (true,78), (true,81)] :=
  resolution 68 (pair191 χ h).1 (step1433 χ h) (by rfl)

private theorem step1435 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,75), (false,63), (false,59), (true,72), (true,78), (true,81)] :=
  resolution 55 (step1434 χ h) (pair143 χ h).2 (by rfl)

private theorem step1436 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,75), (false,63), (true,5), (true,32), (true,72), (true,78), (true,81)] :=
  resolution 59 (pair197 χ h).1 (step1435 χ h) (by rfl)

private theorem step1437 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,75), (false,63), (false,6), (false,4), (true,32), (true,72), (true,78), (true,81)] :=
  resolution 5 (step1436 χ h) (pair7 χ h).2 (by rfl)

private theorem step1438 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,75), (false,63), (false,4), (true,3), (true,9), (true,32), (true,72), (true,78), (true,81)] :=
  resolution 6 (pair14 χ h).1 (step1437 χ h) (by rfl)

private theorem step1439 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,75), (false,63), (false,36), (false,4), (true,3), (true,32), (true,72), (true,78), (true,81)] :=
  resolution 9 (step1438 χ h) (pair202 χ h).2 (by rfl)

private theorem step1440 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,75), (false,63), (false,4), (true,3), (true,28), (true,32), (true,72), (true,78), (true,81)] :=
  resolution 36 (pair79 χ h).1 (step1439 χ h) (by rfl)

private theorem step1441 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,79), (false,68), (false,6), (false,4), (true,32), (true,78), (true,81)] :=
  resolution 5 (step674 χ h) (pair7 χ h).2 (by rfl)

private theorem step1442 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,79), (false,68), (false,4), (true,3), (true,9), (true,32), (true,78), (true,81)] :=
  resolution 6 (pair14 χ h).1 (step1441 χ h) (by rfl)

private theorem step1443 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,79), (false,68), (false,9), (false,1), (true,32), (true,78), (true,81)] :=
  resolution 5 (step674 χ h) (pair15 χ h).2 (by rfl)

private theorem step1444 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,79), (false,68), (false,4), (false,1), (true,3), (true,32), (true,78), (true,81)] :=
  resolution 9 (step1442 χ h) (step1443 χ h) (by rfl)

private theorem step1445 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,68), (false,4), (false,1), (true,3), (true,32), (true,78), (true,80), (true,81)] :=
  resolution 79 (pair171 χ h).1 (step1444 χ h) (by rfl)

private theorem step1446 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,13), (false,4), (false,1), (true,19)] :=
  resolution 22 (step1410 χ h) (pair52 χ h).2 (by rfl)

private theorem step1447 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,4), (false,1), (true,19), (true,40), (true,67)] :=
  resolution 13 (pair212 χ h).1 (step1446 χ h) (by rfl)

private theorem step1448 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,69), (false,68), (false,4), (false,1), (true,19), (true,40)] :=
  resolution 67 (step1447 χ h) (pair151 χ h).2 (by rfl)

private theorem step1449 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,68), (false,4), (false,1), (true,19), (true,40), (true,66), (true,72)] :=
  resolution 69 (pair158 χ h).1 (step1448 χ h) (by rfl)

private theorem step1450 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,75), (false,68), (false,57), (false,4), (false,1), (true,19), (true,40), (true,72)] :=
  resolution 66 (step1449 χ h) (pair178 χ h).2 (by rfl)

private theorem step1451 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,75), (false,68), (false,4), (false,1), (true,19), (true,40), (true,55), (true,56), (true,72)] :=
  resolution 57 (pair131 χ h).1 (step1450 χ h) (by rfl)

private theorem step1452 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,80), (false,75), (false,68), (false,4), (false,1), (true,19), (true,40), (true,55), (true,72)] :=
  resolution 56 (step1451 χ h) (pair189 χ h).2 (by rfl)

private theorem step1453 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,75), (false,68), (false,4), (false,1), (true,3), (true,19), (true,32), (true,40), (true,55), (true,72), (true,78), (true,81)] :=
  resolution 80 (step1445 χ h) (step1452 χ h) (by rfl)

private theorem step1454 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,75), (false,4), (false,1), (true,3), (true,19), (true,32), (true,40), (true,55), (true,72), (true,78), (true,81)] :=
  resolution 68 (pair191 χ h).1 (step1453 χ h) (by rfl)

private theorem step1455 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,75), (false,28), (false,4), (false,1), (true,3), (true,19), (true,32), (true,40), (true,72), (true,78), (true,81)] :=
  resolution 55 (step1454 χ h) (pair192 χ h).2 (by rfl)

private theorem step1456 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,75), (false,63), (false,4), (false,1), (true,3), (true,19), (true,32), (true,40), (true,72), (true,78), (true,81)] :=
  resolution 28 (step1440 χ h) (step1455 χ h) (by rfl)

private theorem step1457 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,75), (false,63), (false,4), (false,1), (true,3), (true,19), (true,40), (true,72), (true,78), (true,81)] :=
  resolution 32 (step1456 χ h) (pair207 χ h).2 (by rfl)

private theorem step1458 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,75), (false,4), (false,1), (true,3), (true,19), (true,40), (true,72), (true,78), (true,81)] :=
  resolution 63 (pair186 χ h).1 (step1457 χ h) (by rfl)

private theorem step1459 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,75), (false,41), (false,10), (false,4), (false,1), (true,3), (true,19), (true,40), (true,78), (true,81)] :=
  resolution 72 (step1458 χ h) (pair223 χ h).2 (by rfl)

private theorem step1460 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,75), (false,41), (false,10), (false,4), (false,1), (true,3), (true,40), (true,78), (true,81)] :=
  resolution 19 (step1459 χ h) (pair48 χ h).2 (by rfl)

private theorem step1461 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,75), (false,42), (false,41), (false,4), (false,1), (true,3), (true,38), (true,40), (true,78), (true,81)] :=
  resolution 10 (step1424 χ h) (step1460 χ h) (by rfl)

private theorem step1462 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,75), (false,42), (false,41), (false,4), (false,1), (true,3), (true,40), (true,78), (true,81)] :=
  resolution 38 (step1461 χ h) (pair243 χ h).2 (by rfl)

private theorem step1463 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,42), (false,41), (false,4), (false,1), (true,3), (true,40), (true,78), (true,81)] :=
  resolution 75 (pair174 χ h).1 (step1462 χ h) (by rfl)

private theorem step1464 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,42), (false,41), (false,4), (false,1), (true,3), (true,40), (true,81)] :=
  resolution 78 (step1463 χ h) (pair247 χ h).2 (by rfl)

private theorem step1465 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,42), (false,41), (false,1), (true,3), (true,40), (true,81)] :=
  resolution 4 (step1409 χ h) (step1464 χ h) (by rfl)

private theorem step1466 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,42), (false,41), (false,1), (true,3), (true,81)] :=
  resolution 40 (step1465 χ h) (pair87 χ h).2 (by rfl)

private theorem step1467 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,41), (false,1), (true,3), (true,81)] :=
  resolution 42 (pair254 χ h).1 (step1466 χ h) (by rfl)

private theorem step1468 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,69), (false,60), (true,58), (true,68)] :=
  resolution 78 (pair183 χ h).1 (pair182 χ h).2 (by rfl)

private theorem step1469 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,72), (false,69), (false,64), (false,60), (true,58)] :=
  resolution 68 (step1468 χ h) (pair159 χ h).2 (by rfl)

private theorem step1470 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,72), (false,69), (false,60), (true,58), (true,65), (true,66)] :=
  resolution 64 (pair147 χ h).1 (step1469 χ h) (by rfl)

private theorem step1471 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,75), (false,72), (false,69), (false,60), (false,55), (true,58), (true,66)] :=
  resolution 65 (step1470 χ h) (pair179 χ h).2 (by rfl)

private theorem step1472 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,72), (false,69), (false,60), (false,55), (true,57), (true,58), (true,66)] :=
  resolution 75 (pair178 χ h).1 (step1471 χ h) (by rfl)

private theorem step1473 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,72), (false,69), (false,60), (false,55), (true,57), (true,58)] :=
  resolution 66 (step1472 χ h) (pair158 χ h).2 (by rfl)

private theorem step1474 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,72), (false,60), (false,55), (true,57), (true,58), (true,81)] :=
  resolution 69 (pair190 χ h).1 (step1473 χ h) (by rfl)

private theorem step1475 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,60), (false,55), (true,57), (true,58), (true,63), (true,81)] :=
  resolution 72 (pair186 χ h).1 (step1474 χ h) (by rfl)

private theorem step1476 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,60), (false,59), (false,55), (true,57), (true,58), (true,81)] :=
  resolution 63 (step1475 χ h) (pair143 χ h).2 (by rfl)

private theorem step1477 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,60), (false,59), (true,56), (true,57), (true,58), (true,81)] :=
  resolution 55 (pair131 χ h).1 (step1476 χ h) (by rfl)

private theorem step1478 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,60), (false,59), (false,29), (false,1), (true,56), (true,58), (true,81)] :=
  resolution 57 (step1477 χ h) (pair195 χ h).2 (by rfl)

private theorem step1479 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,60), (false,59), (false,1), (true,2), (true,56), (true,58), (true,81)] :=
  resolution 29 (pair193 χ h).1 (step1478 χ h) (by rfl)

private theorem step1480 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,62), (false,60), (false,59), (false,1), (true,2), (true,58), (true,81)] :=
  resolution 56 (step1479 χ h) (pair141 χ h).2 (by rfl)

private theorem step1481 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,62), (false,60), (false,59), (false,1), (true,2), (true,81)] :=
  resolution 58 (step1480 χ h) (pair135 χ h).2 (by rfl)

private theorem step1482 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,62), (false,60), (false,1), (true,2), (true,5), (true,32), (true,81)] :=
  resolution 59 (pair197 χ h).1 (step1481 χ h) (by rfl)

private theorem step1483 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,80), (false,62), (true,61), (true,81)] :=
  resolution 71 (pair187 χ h).1 (pair185 χ h).2 (by rfl)

private theorem step1484 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,62), (true,61), (true,79), (true,81)] :=
  resolution 80 (pair171 χ h).1 (step1483 χ h) (by rfl)

private theorem step1485 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,76), (false,73), (false,62), (true,61), (true,81)] :=
  resolution 79 (step1484 χ h) (pair172 χ h).2 (by rfl)

private theorem step1486 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,73), (false,62), (true,61), (true,77), (true,78), (true,81)] :=
  resolution 76 (pair167 χ h).1 (step1485 χ h) (by rfl)

private theorem step1487 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,73), (false,68), (false,62), (false,58), (true,61), (true,77), (true,81)] :=
  resolution 78 (step1486 χ h) (pair183 χ h).2 (by rfl)

private theorem step1488 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,73), (false,68), (false,62), (true,55), (true,61), (true,77), (true,81)] :=
  resolution 58 (pair140 χ h).1 (step1487 χ h) (by rfl)

private theorem step1489 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,73), (false,68), (false,63), (false,62), (true,55), (true,77), (true,81)] :=
  resolution 61 (step1488 χ h) (pair139 χ h).2 (by rfl)

private theorem step1490 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,73), (false,68), (false,62), (true,55), (true,72), (true,77), (true,81)] :=
  resolution 63 (pair186 χ h).1 (step1489 χ h) (by rfl)

private theorem step1491 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,73), (false,68), (false,64), (false,62), (true,55), (true,77), (true,81)] :=
  resolution 72 (step1490 χ h) (pair159 χ h).2 (by rfl)

private theorem step1492 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,73), (false,64), (false,62), (true,55), (true,77), (true,81)] :=
  resolution 68 (pair191 χ h).1 (step1491 χ h) (by rfl)

private theorem step1493 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,73), (false,64), (false,62), (true,77), (true,81)] :=
  resolution 55 (step1492 χ h) (pair176 χ h).2 (by rfl)

private theorem step1494 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,73), (false,62), (true,10), (true,37), (true,77), (true,81)] :=
  resolution 64 (pair208 χ h).1 (step1493 χ h) (by rfl)

private theorem step1495 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,78), (false,60), (true,57), (true,81)] :=
  resolution 69 (pair190 χ h).1 (pair182 χ h).2 (by rfl)

private theorem step1496 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,60), (true,57), (true,76), (true,77), (true,81)] :=
  resolution 78 (pair167 χ h).1 (step1495 χ h) (by rfl)

private theorem step1497 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,79), (false,73), (false,60), (true,57), (true,77), (true,81)] :=
  resolution 76 (step1496 χ h) (pair172 χ h).2 (by rfl)

private theorem step1498 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,73), (false,60), (true,57), (true,77), (true,80), (true,81)] :=
  resolution 79 (pair171 χ h).1 (step1497 χ h) (by rfl)

private theorem step1499 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,73), (false,71), (false,62), (false,60), (true,57), (true,77), (true,81)] :=
  resolution 80 (step1498 χ h) (pair185 χ h).2 (by rfl)

private theorem step1500 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,73), (false,62), (false,60), (true,57), (true,61), (true,77), (true,81)] :=
  resolution 71 (pair187 χ h).1 (step1499 χ h) (by rfl)

private theorem step1501 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,73), (false,63), (false,62), (false,60), (true,61), (true,77), (true,81)] :=
  resolution 57 (step1500 χ h) (pair142 χ h).2 (by rfl)

private theorem step1502 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,73), (false,63), (false,62), (false,60), (true,77), (true,81)] :=
  resolution 61 (step1501 χ h) (pair139 χ h).2 (by rfl)

private theorem step1503 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,73), (false,62), (false,60), (true,72), (true,77), (true,81)] :=
  resolution 63 (pair186 χ h).1 (step1502 χ h) (by rfl)

private theorem step1504 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,73), (false,62), (false,60), (false,41), (false,10), (true,77), (true,81)] :=
  resolution 72 (step1503 χ h) (pair223 χ h).2 (by rfl)

private theorem step1505 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,73), (false,62), (false,60), (false,41), (true,37), (true,77), (true,81)] :=
  resolution 10 (step1494 χ h) (step1504 χ h) (by rfl)

private theorem step1506 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,73), (false,62), (false,60), (false,41), (false,1), (true,77), (true,81)] :=
  resolution 37 (step1505 χ h) (pair240 χ h).2 (by rfl)

private theorem step1507 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,62), (false,60), (false,41), (false,1), (true,77), (true,81)] :=
  resolution 73 (pair175 χ h).1 (step1506 χ h) (by rfl)

private theorem step1508 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,62), (false,60), (false,41), (false,5), (false,1), (true,81)] :=
  resolution 77 (step1507 χ h) (pair245 χ h).2 (by rfl)

private theorem step1509 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,62), (false,60), (false,41), (false,1), (true,2), (true,32), (true,81)] :=
  resolution 5 (step1482 χ h) (step1508 χ h) (by rfl)

private theorem step1510 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,60), (false,41), (false,1), (true,2), (true,32), (true,81)] :=
  resolution 62 (pair205 χ h).1 (step1509 χ h) (by rfl)

private theorem step1511 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,41), (false,1), (true,2), (true,4), (true,32), (true,81)] :=
  resolution 60 (pair199 χ h).1 (step1510 χ h) (by rfl)

private theorem step1512 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,9), (false,1), (true,4), (true,6)] :=
  resolution 5 (pair7 χ h).1 (pair15 χ h).2 (by rfl)

private theorem step1513 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,9), (false,3), (false,1), (true,4)] :=
  resolution 6 (step1512 χ h) (pair14 χ h).2 (by rfl)

private theorem step1514 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,3), (false,1), (true,4), (true,45), (true,81)] :=
  resolution 9 (pair250 χ h).1 (step1513 χ h) (by rfl)

private theorem step1515 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,72), (false,18), (false,3), (false,1), (true,4), (true,81)] :=
  resolution 45 (step1514 χ h) (pair218 χ h).2 (by rfl)

private theorem step1516 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,72), (false,3), (false,1), (true,4), (true,10), (true,14), (true,81)] :=
  resolution 18 (pair31 χ h).1 (step1515 χ h) (by rfl)

private theorem step1517 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,72), (false,41), (false,3), (false,1), (true,4), (true,14), (true,81)] :=
  resolution 10 (step1516 χ h) (pair223 χ h).2 (by rfl)

private theorem step1518 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,41), (false,3), (false,1), (true,4), (true,14), (true,63), (true,81)] :=
  resolution 72 (pair186 χ h).1 (step1517 χ h) (by rfl)

private theorem step1519 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,41), (false,32), (false,3), (false,1), (true,4), (true,14), (true,81)] :=
  resolution 63 (step1518 χ h) (pair207 χ h).2 (by rfl)

private theorem step1520 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,41), (false,3), (false,1), (true,2), (true,4), (true,14), (true,81)] :=
  resolution 32 (step1511 χ h) (step1519 χ h) (by rfl)

private theorem step1521 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,26), (false,8), (true,7), (true,27)] :=
  resolution 17 (pair59 χ h).1 (pair57 χ h).2 (by rfl)

private theorem step1522 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,26), (false,23), (false,19), (false,8), (true,7)] :=
  resolution 27 (step1521 χ h) (pair47 χ h).2 (by rfl)

private theorem step1523 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,26), (false,23), (false,8), (true,7), (true,20), (true,21)] :=
  resolution 19 (pair35 χ h).1 (step1522 χ h) (by rfl)

private theorem step1524 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,26), (false,23), (false,11), (false,8), (false,1), (true,7), (true,20)] :=
  resolution 21 (step1523 χ h) (pair51 χ h).2 (by rfl)

private theorem step1525 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,26), (false,23), (false,8), (false,1), (true,2), (true,7), (true,20)] :=
  resolution 11 (pair49 χ h).1 (step1524 χ h) (by rfl)

private theorem step1526 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,26), (false,23), (false,8), (false,1), (true,2), (true,7)] :=
  resolution 20 (step1525 χ h) (pair45 χ h).2 (by rfl)

private theorem step1527 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,26), (false,8), (false,1), (true,2), (true,5), (true,7), (true,14)] :=
  resolution 23 (pair53 χ h).1 (step1526 χ h) (by rfl)

private theorem step1528 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,26), (false,1), (true,2), (true,5), (true,7), (true,14)] :=
  resolution 8 (pair13 χ h).1 (step1527 χ h) (by rfl)

private theorem step1529 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,77), (false,41), (false,26), (false,1), (true,2), (true,7), (true,14)] :=
  resolution 5 (step1528 χ h) (pair245 χ h).2 (by rfl)

private theorem step1530 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,41), (false,26), (false,1), (true,2), (true,7), (true,14), (true,73), (true,81)] :=
  resolution 77 (pair175 χ h).1 (step1529 χ h) (by rfl)

private theorem step1531 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,41), (false,37), (false,26), (false,1), (true,2), (true,7), (true,14), (true,81)] :=
  resolution 73 (step1530 χ h) (pair240 χ h).2 (by rfl)

private theorem step1532 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,41), (false,26), (false,1), (true,2), (true,7), (true,14), (true,38), (true,39), (true,81)] :=
  resolution 37 (pair83 χ h).1 (step1531 χ h) (by rfl)

private theorem step1533 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,75), (false,41), (false,26), (false,1), (true,2), (true,7), (true,14), (true,39), (true,81)] :=
  resolution 38 (step1532 χ h) (pair243 χ h).2 (by rfl)

private theorem step1534 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,75), (false,41), (false,26), (false,3), (false,1), (true,2), (true,7), (true,14), (true,81)] :=
  resolution 39 (step1533 χ h) (pair242 χ h).2 (by rfl)

private theorem step1535 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,41), (false,26), (false,3), (false,1), (true,2), (true,7), (true,14), (true,78), (true,81)] :=
  resolution 75 (pair174 χ h).1 (step1534 χ h) (by rfl)

private theorem step1536 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,41), (false,26), (false,4), (false,3), (false,1), (true,2), (true,7), (true,14), (true,81)] :=
  resolution 78 (step1535 χ h) (pair247 χ h).2 (by rfl)

private theorem step1537 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,41), (false,26), (false,4), (false,3), (false,1), (true,2), (true,14), (true,81)] :=
  resolution 7 (step1536 χ h) (pair12 χ h).2 (by rfl)

private theorem step1538 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,41), (false,26), (false,3), (false,1), (true,2), (true,14), (true,81)] :=
  resolution 4 (step1520 χ h) (step1537 χ h) (by rfl)

private theorem step1539 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,41), (false,3), (false,1), (true,2), (true,14), (true,81)] :=
  resolution 26 (pair61 χ h).1 (step1538 χ h) (by rfl)

private theorem step1540 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,72), (false,1), (true,2), (true,56), (true,75), (true,81)] :=
  resolution 29 (pair193 χ h).1 (step1030 χ h) (by rfl)

private theorem step1541 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,72), (false,65), (false,55), (false,1), (true,2), (true,56), (true,81)] :=
  resolution 75 (step1540 χ h) (pair179 χ h).2 (by rfl)

private theorem step1542 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,72), (false,55), (false,1), (true,2), (true,56), (true,68), (true,71), (true,81)] :=
  resolution 65 (pair157 χ h).1 (step1541 χ h) (by rfl)

private theorem step1543 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,80), (false,72), (false,62), (false,55), (false,1), (true,2), (true,56), (true,68), (true,81)] :=
  resolution 71 (step1542 χ h) (pair185 χ h).2 (by rfl)

private theorem step1544 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,72), (false,62), (false,55), (false,1), (true,2), (true,56), (true,68), (true,81)] :=
  resolution 80 (pair189 χ h).1 (step1543 χ h) (by rfl)

private theorem step1545 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,62), (false,55), (false,1), (true,2), (true,56), (true,63), (true,68), (true,81)] :=
  resolution 72 (pair186 χ h).1 (step1544 χ h) (by rfl)

private theorem step1546 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,62), (false,59), (false,55), (false,1), (true,2), (true,56), (true,68), (true,81)] :=
  resolution 63 (step1545 χ h) (pair143 χ h).2 (by rfl)

private theorem step1547 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,62), (false,59), (false,55), (false,1), (true,2), (true,68), (true,81)] :=
  resolution 56 (step1546 χ h) (pair141 χ h).2 (by rfl)

private theorem step1548 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,62), (false,55), (false,1), (true,2), (true,5), (true,32), (true,68), (true,81)] :=
  resolution 59 (pair197 χ h).1 (step1547 χ h) (by rfl)

private theorem step1549 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,62), (false,55), (false,9), (false,1), (true,2), (true,32), (true,68), (true,81)] :=
  resolution 5 (step1548 χ h) (pair15 χ h).2 (by rfl)

private theorem step1550 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,62), (false,55), (false,1), (true,2), (true,32), (true,45), (true,68), (true,81)] :=
  resolution 9 (pair250 χ h).1 (step1549 χ h) (by rfl)

private theorem step1551 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,55), (false,1), (true,2), (true,32), (true,45), (true,68), (true,81)] :=
  resolution 62 (pair205 χ h).1 (step1550 χ h) (by rfl)

private theorem step1552 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,55), (false,54), (false,36), (false,1), (true,2), (true,32), (true,68), (true,81)] :=
  resolution 45 (step1551 χ h) (pair122 χ h).2 (by rfl)

private theorem step1553 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,55), (false,54), (false,1), (true,2), (true,28), (true,32), (true,68), (true,81)] :=
  resolution 36 (pair79 χ h).1 (step1552 χ h) (by rfl)

private theorem step1554 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,57), (false,55), (false,1), (true,2)] :=
  resolution 56 (step1227 χ h) (pair131 χ h).2 (by rfl)

private theorem step1555 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,55), (false,1), (true,2), (true,69), (true,81)] :=
  resolution 57 (pair190 χ h).1 (step1554 χ h) (by rfl)

private theorem step1556 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,72), (false,66), (false,55), (false,1), (true,2), (true,81)] :=
  resolution 69 (step1555 χ h) (pair158 χ h).2 (by rfl)

private theorem step1557 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,72), (false,55), (false,1), (true,2), (true,10), (true,38), (true,81)] :=
  resolution 66 (pair211 χ h).1 (step1556 χ h) (by rfl)

private theorem step1558 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,72), (false,56), (false,55), (true,75), (true,81)] :=
  resolution 57 (step606 χ h) (pair131 χ h).2 (by rfl)

private theorem step1559 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,72), (false,55), (true,2), (true,29), (true,75), (true,81)] :=
  resolution 56 (pair193 χ h).1 (step1558 χ h) (by rfl)

private theorem step1560 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,72), (false,55), (false,47), (false,38), (true,2), (true,75), (true,81)] :=
  resolution 29 (step1559 χ h) (pair113 χ h).2 (by rfl)

private theorem step1561 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,72), (false,55), (false,38), (true,2), (true,50), (true,53), (true,75), (true,81)] :=
  resolution 47 (pair109 χ h).1 (step1560 χ h) (by rfl)

private theorem step1562 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,72), (false,55), (false,54), (false,52), (false,38), (true,2), (true,50), (true,75), (true,81)] :=
  resolution 53 (step1561 χ h) (pair107 χ h).2 (by rfl)

private theorem step1563 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,72), (false,55), (false,54), (false,38), (true,2), (true,28), (true,40), (true,50), (true,75), (true,81)] :=
  resolution 52 (pair124 χ h).1 (step1562 χ h) (by rfl)

private theorem step1564 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,78), (false,76), (true,73), (true,81)] :=
  resolution 77 (pair175 χ h).1 (pair167 χ h).2 (by rfl)

private theorem step1565 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,78), (true,73), (true,79), (true,81)] :=
  resolution 76 (pair172 χ h).1 (step1564 χ h) (by rfl)

private theorem step1566 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,78), (false,64), (false,55), (true,79), (true,81)] :=
  resolution 73 (step1565 χ h) (pair176 χ h).2 (by rfl)

private theorem step1567 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,78), (false,55), (true,10), (true,37), (true,79), (true,81)] :=
  resolution 64 (pair208 χ h).1 (step1566 χ h) (by rfl)

private theorem step1568 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,78), (false,55), (false,43), (false,40), (true,10), (true,79), (true,81)] :=
  resolution 37 (step1567 χ h) (pair92 χ h).2 (by rfl)

private theorem step1569 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,78), (false,55), (false,40), (true,10), (true,44), (true,45), (true,79), (true,81)] :=
  resolution 43 (pair91 χ h).1 (step1568 χ h) (by rfl)

private theorem step1570 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,78), (false,55), (false,54), (false,40), (false,36), (true,10), (true,44), (true,79), (true,81)] :=
  resolution 45 (step1569 χ h) (pair122 χ h).2 (by rfl)

private theorem step1571 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,78), (false,55), (false,54), (false,40), (true,9), (true,10), (true,44), (true,63), (true,79), (true,81)] :=
  resolution 36 (pair202 χ h).1 (step1570 χ h) (by rfl)

private theorem step1572 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,78), (false,55), (false,54), (false,40), (false,8), (false,7), (true,10), (true,44), (true,63), (true,79), (true,81)] :=
  resolution 9 (step1571 χ h) (pair11 χ h).2 (by rfl)

private theorem step1573 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,78), (false,55), (false,54), (false,40), (false,7), (true,2), (true,5), (true,10), (true,44), (true,63), (true,79), (true,81)] :=
  resolution 8 (pair13 χ h).1 (step1572 χ h) (by rfl)

private theorem step1574 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,43), (false,40), (true,10), (true,64)] :=
  resolution 37 (pair208 χ h).1 (pair92 χ h).2 (by rfl)

private theorem step1575 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,40), (true,10), (true,44), (true,45), (true,64)] :=
  resolution 43 (pair91 χ h).1 (step1574 χ h) (by rfl)

private theorem step1576 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,54), (false,40), (false,36), (true,10), (true,44), (true,64)] :=
  resolution 45 (step1575 χ h) (pair122 χ h).2 (by rfl)

private theorem step1577 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,54), (false,40), (true,9), (true,10), (true,44), (true,63), (true,64)] :=
  resolution 36 (pair202 χ h).1 (step1576 χ h) (by rfl)

private theorem step1578 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,73), (false,55), (false,54), (false,40), (true,9), (true,10), (true,44), (true,63)] :=
  resolution 64 (step1577 χ h) (pair176 χ h).2 (by rfl)

private theorem step1579 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,55), (false,54), (false,40), (true,9), (true,10), (true,44), (true,63), (true,76), (true,79)] :=
  resolution 73 (pair172 χ h).1 (step1578 χ h) (by rfl)

private theorem step1580 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,78), (false,77), (false,55), (false,54), (false,40), (true,9), (true,10), (true,44), (true,63), (true,79)] :=
  resolution 76 (step1579 χ h) (pair167 χ h).2 (by rfl)

private theorem step1581 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,78), (false,55), (false,54), (false,40), (true,9), (true,10), (true,44), (true,59), (true,63), (true,68), (true,79)] :=
  resolution 77 (pair181 χ h).1 (step1580 χ h) (by rfl)

private theorem step1582 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,78), (false,55), (false,54), (false,40), (false,32), (false,5), (true,9), (true,10), (true,44), (true,63), (true,68), (true,79)] :=
  resolution 59 (step1581 χ h) (pair197 χ h).2 (by rfl)

private theorem step1583 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,78), (false,55), (false,54), (false,40), (false,32), (false,5), (false,1), (true,10), (true,44), (true,63), (true,68), (true,79)] :=
  resolution 9 (step1582 χ h) (pair15 χ h).2 (by rfl)

private theorem step1584 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,78), (false,55), (false,54), (false,40), (false,32), (false,7), (false,1), (true,2), (true,10), (true,44), (true,63), (true,68), (true,79), (true,81)] :=
  resolution 5 (step1573 χ h) (step1583 χ h) (by rfl)

private theorem step1585 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,78), (false,55), (false,54), (false,40), (false,32), (false,7), (false,1), (true,2), (true,10), (true,44), (true,63), (true,68), (true,81)] :=
  resolution 79 (step1584 χ h) (pair252 χ h).2 (by rfl)

private theorem step1586 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,78), (false,72), (false,55), (false,54), (false,38), (false,32), (false,7), (false,1), (true,2), (true,10), (true,28), (true,44), (true,50), (true,63), (true,68), (true,75), (true,81)] :=
  resolution 40 (step1563 χ h) (step1585 χ h) (by rfl)

private theorem step1587 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,78), (false,72), (false,55), (false,54), (false,38), (false,32), (false,1), (true,2), (true,10), (true,28), (true,44), (true,50), (true,63), (true,68), (true,75), (true,81)] :=
  resolution 7 (pair251 χ h).1 (step1586 χ h) (by rfl)

private theorem step1588 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,72), (false,55), (false,54), (false,38), (false,32), (false,1), (true,2), (true,10), (true,28), (true,44), (true,50), (true,63), (true,68), (true,75), (true,81)] :=
  resolution 78 (pair174 χ h).1 (step1587 χ h) (by rfl)

private theorem step1589 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,72), (false,55), (false,54), (false,38), (false,32), (false,1), (true,2), (true,10), (true,28), (true,44), (true,50), (true,63), (true,68), (true,81)] :=
  resolution 75 (step1588 χ h) (pair243 χ h).2 (by rfl)

private theorem step1590 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,72), (false,55), (false,54), (false,41), (false,38), (false,32), (false,1), (true,2), (true,10), (true,28), (true,50), (true,63), (true,68), (true,81)] :=
  resolution 44 (step1589 χ h) (pair93 χ h).2 (by rfl)

private theorem step1591 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,72), (false,55), (false,54), (false,41), (false,32), (false,1), (true,2), (true,10), (true,28), (true,50), (true,63), (true,68), (true,81)] :=
  resolution 38 (step1557 χ h) (step1590 χ h) (by rfl)

private theorem step1592 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,72), (false,55), (false,54), (false,41), (false,32), (false,1), (true,2), (true,28), (true,50), (true,63), (true,68), (true,81)] :=
  resolution 10 (step1591 χ h) (pair223 χ h).2 (by rfl)

private theorem step1593 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,55), (false,54), (false,41), (false,32), (false,1), (true,2), (true,28), (true,50), (true,63), (true,68), (true,81)] :=
  resolution 72 (pair186 χ h).1 (step1592 χ h) (by rfl)

private theorem step1594 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,55), (false,54), (false,41), (false,32), (false,1), (true,2), (true,28), (true,50), (true,68), (true,81)] :=
  resolution 63 (step1593 χ h) (pair207 χ h).2 (by rfl)

private theorem step1595 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,55), (false,54), (false,41), (false,32), (false,1), (true,2), (true,28), (true,68), (true,81)] :=
  resolution 50 (step1594 χ h) (pair117 χ h).2 (by rfl)

private theorem step1596 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,55), (false,54), (false,41), (false,1), (true,2), (true,28), (true,68), (true,81)] :=
  resolution 32 (step1553 χ h) (step1595 χ h) (by rfl)

private theorem step1597 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,55), (false,41), (false,1), (true,2), (true,27), (true,28), (true,68), (true,81)] :=
  resolution 54 (pair234 χ h).1 (step1596 χ h) (by rfl)

private theorem step1598 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,55), (false,41), (false,1), (true,2), (true,27), (true,68), (true,81)] :=
  resolution 28 (step1597 χ h) (pair192 χ h).2 (by rfl)

private theorem step1599 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,41), (false,1), (true,2), (true,27), (true,68), (true,81)] :=
  resolution 55 (pair191 χ h).1 (step1598 χ h) (by rfl)

private theorem step1600 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,41), (false,14), (false,1), (true,2), (true,27), (true,81)] :=
  resolution 68 (step1599 χ h) (pair213 χ h).2 (by rfl)

private theorem step1601 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,41), (false,14), (false,1), (true,2), (true,81)] :=
  resolution 27 (step1600 χ h) (pair63 χ h).2 (by rfl)

private theorem step1602 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,41), (false,3), (false,1), (true,2), (true,81)] :=
  resolution 14 (step1539 χ h) (step1601 χ h) (by rfl)

private theorem step1603 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,41), (false,3), (false,1), (true,81)] :=
  resolution 2 (step1602 χ h) (pair3 χ h).2 (by rfl)

private theorem step1604 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,41), (false,1), (true,81)] :=
  resolution 3 (step1467 χ h) (step1603 χ h) (by rfl)

private theorem step1605 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,41), (false,1)] :=
  resolution 81 (step1604 χ h) (pair255 χ h).2 (by rfl)

private theorem step1606 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [(false,1)] :=
  resolution 41 (step1351 χ h) (step1605 χ h) (by rfl)

private theorem step1607 (χ : Coloring) (h : Avoids χ) :
    Clause (colorAt χ) [] :=
  resolution 1 (step899 χ h) (step1606 χ h) (by rfl)

theorem target_bound : target_pred (4) := by
  refine ⟨by norm_num, ?_⟩
  intro χ
  refine ⟨le_rfl, ?_⟩
  by_contra h
  have havoid : Avoids χ := by
    intro w hw hmono
    exact h ⟨w,hw,hmono⟩
  have hfalse : Clause (colorAt χ) [] := (step1607 χ havoid)
  simpa [Clause] using hfalse

end SharpBounds

#print axioms SharpBounds.target_bound
