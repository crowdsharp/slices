import Pass101.W1
import Pass101.W2
import Pass101.W3
import Pass101.W4
import Pass101.W5
import Pass100.AllWindows

namespace Subcubic.Pass101
open Pass95 Pass96 Oppermann

def remaining : Fin 8 → ℕ
  | 0 => 304
  | 1 => 319
  | 2 => 358
  | 3 => 386
  | 4 => 449
  | _ => 480

theorem tail_cells (i : Fin 8) {x : ℝ} (hx : 1≤x) (hi : inWindow i (X x))
    (j : Fin 480) (hj : remaining i ≤ j.val) : Pass99.CellBound (Pass99.table i) i x j := by
  by_cases ho : Pass100.remaining i ≤ j.val
  · exact Pass100.tail_cells i hx hi j ho
  fin_cases i
  · exact W1.new_cells hx hi j hj (lt_of_not_ge ho)
  · exact W2.new_cells hx hi j hj (lt_of_not_ge ho)
  · exact W3.new_cells hx hi j hj (lt_of_not_ge ho)
  · exact W4.new_cells hx hi j hj (lt_of_not_ge ho)
  · exact W5.new_cells hx hi j hj (lt_of_not_ge ho)
  all_goals exact (ho hj).elim

def RemainingQuotientCells : Prop := ∀ i : Fin 8, ∀ x : ℝ, 1≤x → inWindow i (X x) →
  ∀ j : Fin 480, j.val < remaining i → Pass99.CellBound (Pass99.table i) i x j

theorem upper_deletion_of_remaining (hm : PartialMertensInput 100000 (7/25000))
    (h : RemainingQuotientCells) : UpperDeletionInput := by
  apply Pass100.upper_deletion_of_remaining hm
  intro i x hx hi j _
  by_cases hj : j.val < remaining i
  · exact h i x hx hi j hj
  · exact tail_cells i hx hi j (le_of_not_gt hj)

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

end Subcubic.Pass101
