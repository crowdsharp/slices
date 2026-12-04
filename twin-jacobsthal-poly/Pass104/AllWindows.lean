import Pass104.ElementarySquare
import Pass104.Bound1
import Pass104.Bound2
import Pass104.Bound3
import Pass104.Bound4
import Pass104.Bound5
import Pass104.Bound6
import Pass104.Bound7
import Pass103.TailCount

namespace Subcubic.Pass104
open Pass95 Pass96 Oppermann

def budget : Fin 8 → ℚ
  | 0 => Bound1.budget
  | 1 => Bound2.budget
  | 2 => Bound3.budget
  | 3 => Bound4.budget
  | 4 => Bound5.budget
  | 5 => Bound6.budget
  | 6 => Bound7.budget
  | 7 => (windowTerms 7).upperSelberg

theorem upper_deletion (hm : PartialMertensInput 100000 (7/25000))
    (i : Fin 8) {x : ℝ} (hx : 1≤x) (hi : inWindow i (X x)) :
    weightedDeletion i x ≤ 2*(budget i:ℝ)*countScale x := by
  fin_cases i
  · exact Bound1.upper hm hx hi
  · exact Bound2.upper hm hx hi
  · exact Bound3.upper hm hx hi
  · exact Bound4.upper hm hx hi
  · exact Bound5.upper hm hx hi
  · exact Bound6.upper hm hx hi
  · exact Bound7.upper hm hx hi
  · exact Pass103.w8_upper_deletion hm hx hi

/-- Five windows also meet the manuscript's original aggregate upper budget. -/
theorem original_upper (hm : PartialMertensInput 100000 (7/25000)) {i : Fin 8}
    (hwin : i.val≤3 ∨ i=7) {x : ℝ} (hx : 1≤x) (hi : inWindow i (X x)) :
    weightedDeletion i x ≤ 2*((windowTerms i).upperSelberg:ℝ)*countScale x := by
  have hb : budget i ≤ (windowTerms i).upperSelberg := by
    fin_cases i <;> first | decide +kernel | exact False.elim ((by decide +kernel : ¬(_ ∨ _)) hwin)
  apply (upper_deletion hm i hx hi).trans
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Rat.cast_le.mpr hb) (by norm_num))
    (scale_pos hx (window_start_le hi)).le

theorem window_margin (i : Fin 8) :
    (486244027/10000000000:ℝ)*weight i <
      2*(((windowTerms i).lowerSieve:ℝ)-((windowTerms i).remainder:ℝ)-(budget i:ℝ))-
        weight i*squareFactor i := by
  fin_cases i <;> norm_num [budget,weight,squareFactor,zMin,rho,zFloor,rootFloor,logFloor,
    decade,siftExponent,windowTerms,Bound1.budget,Bound2.budget,Bound3.budget,Bound4.budget,
    Bound5.budget,Bound6.budget,Bound7.budget]

/-- The count throughout W1–W8 uses no quotient-bin hypotheses. -/
theorem count_floor {F f C₂ : ℝ → ℝ}
    (hlower : PublishedPrimeSetLowerInput f C₂)
    (hext : PublishedExtendedSieveForms Real.eulerMascheroniConstant F f)
    (hM : MertensLowerInput Real.eulerMascheroniConstant)
    (hp : PartialMertensInput 100000 (7/25000)) (hC : LowerCoefficientInput C₂)
    {x : ℝ} (hx : 1≤x) (hs : windowStart ≤ X x) :
    (486244027/10000000000:ℝ)*countScale x < (witnessSet x).ncard := by
  obtain ⟨i,hi⟩ := windows_cover hs
  have hm := mul_lt_mul_of_pos_right (window_margin i) (scale_pos hx hs)
  have hw : 0<weight i := by exact_mod_cast (window_arithmetic i).2.2.1
  apply (mul_lt_mul_left hw).mp
  linarith only [hm, Pass98.lower_sieve hlower hext hM hp hC i x hx hi,
    upper_deletion hp i hx hi,square_deletion hx hi,weighted_expression_le_witness_count hx hi]

end Subcubic.Pass104
