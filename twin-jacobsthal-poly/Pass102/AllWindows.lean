import Pass102.W1
import Pass102.W2
import Pass102.W3
import Pass102.W4
import Pass102.W5
import Pass102.W6
import Pass102.W7
import Pass102.W8
import Pass101.AllWindows

namespace Subcubic.Pass102
open Pass95 Pass96 Oppermann

def covered : Fin 8 → ℕ → Bool
  | 0, j => decide (W1.Covered j)
  | 1, j => decide (W2.Covered j)
  | 2, j => decide (W3.Covered j)
  | 3, j => decide (W4.Covered j)
  | 4, j => decide (W5.Covered j)
  | 5, j => decide (W6.Covered j)
  | 6, j => decide (W7.Covered j)
  | 7, j => decide (W8.Covered j)

theorem new_cells (i : Fin 8) {x : ℝ} (hx : 1≤x) (hi : inWindow i (X x))
    (j : Fin 480) (h : covered i j = true) : Pass99.CellBound (Pass99.table i) i x j := by
  fin_cases i
  · exact W1.cells hx hi j (of_decide_eq_true h)
  · exact W2.cells hx hi j (of_decide_eq_true h)
  · exact W3.cells hx hi j (of_decide_eq_true h)
  · exact W4.cells hx hi j (of_decide_eq_true h)
  · exact W5.cells hx hi j (of_decide_eq_true h)
  · exact W6.cells hx hi j (of_decide_eq_true h)
  · exact W7.cells hx hi j (of_decide_eq_true h)
  · exact W8.cells hx hi j (of_decide_eq_true h)

/-- The indices below the old tail can now contain proved interior runs. -/
def missing (i : Fin 8) (j : ℕ) : Bool :=
  decide (j<Pass101.remaining i) && !covered i j

def missingCount (i : Fin 8) := (List.range 480).countP (missing i)

private theorem count1 : missingCount 0=227 := by decide +kernel
private theorem count2 : missingCount 1=248 := by decide +kernel
private theorem count3 : missingCount 2=299 := by decide +kernel
private theorem count4 : missingCount 3=343 := by decide +kernel
private theorem count5 : missingCount 4=415 := by decide +kernel
private theorem count6 : missingCount 5=478 := by decide +kernel
private theorem count7 : missingCount 6=479 := by decide +kernel
private theorem count8 : missingCount 7=232 := by decide +kernel

theorem remaining_count : missingCount 0+missingCount 1+missingCount 2+missingCount 3+missingCount 4+missingCount 5+missingCount 6+missingCount 7 = 2721 := by
  rw [count1,count2,count3,count4,count5,count6,count7,count8]

def RemainingQuotientCells : Prop := ∀ i : Fin 8, ∀ x : ℝ, 1≤x → inWindow i (X x) →
  ∀ j : Fin 480, missing i j = true → Pass99.CellBound (Pass99.table i) i x j

theorem upper_deletion_of_remaining (hm : PartialMertensInput 100000 (7/25000))
    (h : RemainingQuotientCells) : UpperDeletionInput := by
  apply Pass101.upper_deletion_of_remaining hm
  intro i x hx hi j hj
  cases he : covered i j with
  | true => exact new_cells i hx hi j he
  | false => exact h i x hx hi j (by simp [missing,he,hj])

theorem count_floor_of_remaining {F f C₂ : ℝ → ℝ}
    (hlower : PublishedPrimeSetLowerInput f C₂)
    (hext : PublishedExtendedSieveForms Real.eulerMascheroniConstant F f)
    (hM : MertensLowerInput Real.eulerMascheroniConstant)
    (hp : PartialMertensInput 100000 (7/25000)) (hC : LowerCoefficientInput C₂)
    (hsq : PrimeSquareIntervalInput) (hpi : PrimeCountingInput)
    (hcells : RemainingQuotientCells) {x : ℝ} (hx : 1≤x) (hs : windowStart ≤ X x) :
    (4862440/100000000:ℝ)*countScale x < (witnessSet x).ncard :=
  Pass98.count_floor_of_upper_deletion hlower hext hM hp hC hsq hpi
    (upper_deletion_of_remaining hp hcells) hx hs

end Subcubic.Pass102
