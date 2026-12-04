import Pass103.W8
import Pass102.AllWindows

namespace Subcubic.Pass103
open Pass95 Pass96 Oppermann

/-- Every quotient bin in the unbounded window holds under the existing partial Mertens input. -/
theorem w8_all_cells (hm : PartialMertensInput 100000 (7/25000))
    {x : ℝ} (hx : 1≤x) (hi : inWindow 7 (X x)) (j : Fin 480) :
    Pass99.CellBound Pass99.W8.table 7 x j := by
  by_cases hj : j.val<232
  · exact W8.cells hm hx hi j ⟨Nat.zero_le _,hj⟩
  · exact Pass102.W8.cells hx hi j ⟨le_of_not_gt hj,j.isLt⟩

theorem w8_upper_deletion (hm : PartialMertensInput 100000 (7/25000))
    {x : ℝ} (hx : 1≤x) (hi : inWindow 7 (X x)) :
    weightedDeletion 7 x ≤ 2*((windowTerms 7).upperSelberg:ℝ)*countScale x :=
  Pass99.deletion_of_cells (Pass99.certified 7) (Pass99.table_parameters 7).1
    (Pass99.table_parameters 7).2 hm (fun _ hy hwin => w8_all_cells hm hy hwin) hx hi

/-- Quantitative almost-prime count on the unbounded window, without quotient-cell hypotheses. -/
theorem w8_count_floor {F f C₂ : ℝ → ℝ}
    (hlower : PublishedPrimeSetLowerInput f C₂)
    (hext : PublishedExtendedSieveForms Real.eulerMascheroniConstant F f)
    (hM : MertensLowerInput Real.eulerMascheroniConstant)
    (hp : PartialMertensInput 100000 (7/25000)) (hC : LowerCoefficientInput C₂)
    (hsq : PrimeSquareIntervalInput) (hpi : PrimeCountingInput)
    {x : ℝ} (hx : 1≤x) (hi : (10:ℝ)^750≤X x) :
    (486244027/10000000000:ℝ)*countScale x < (witnessSet x).ncard := by
  change inWindow 7 (X x) at hi
  have hmarg : (486244027/10000000000:ℝ)*weight 7 <
      2*(((windowTerms 7).lowerSieve:ℝ)-((windowTerms 7).remainder:ℝ)-
         ((windowTerms 7).upperSelberg:ℝ))-weight 7*squareCoefficient 7 := by
    norm_num [weight,squareCoefficient,rho,zFloor,rootFloor,logFloor,decade,siftExponent,windowTerms]
  have hm := mul_lt_mul_of_pos_right hmarg (scale_pos hx (window_start_le hi))
  have hw : 0<weight 7 := by exact_mod_cast (window_arithmetic 7).2.2.1
  apply (mul_lt_mul_left hw).mp
  linarith only [hm, Pass98.lower_sieve hlower hext hM hp hC 7 x hx hi,
    w8_upper_deletion hp hx hi,square_deletion_bound hsq hpi hx hi,weighted_expression_le_witness_count hx hi]

end Subcubic.Pass103
