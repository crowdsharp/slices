import Pass96.SquareLoss

namespace Subcubic.Pass96
open Pass95 Oppermann

/-- Lower-sieve mass after its remainder charge, and upper bound on the
log-weighted prime deletion, in the common 2·countScale normalization. -/
def LowerSieveInput : Prop := ∀ (i : Fin 8) (x : ℝ), 1 ≤ x → inWindow i (X x) →
    2 * (((windowTerms i).lowerSieve : ℝ) - ((windowTerms i).remainder : ℝ)) * countScale x
      ≤ siftedMass i x

def UpperDeletionInput : Prop := ∀ (i : Fin 8) (x : ℝ), 1 ≤ x → inWindow i (X x) →
    weightedDeletion i x ≤ 2 * ((windowTerms i).upperSelberg : ℝ) * countScale x

theorem count_input_of_sieve_bounds (hprime : PrimeSquareIntervalInput) (hpi : PrimeCountingInput)
    (hlower : LowerSieveInput) (hupper : UpperDeletionInput) : WindowCountInput := by
  intro i x hx hi
  have hsum := weighted_expression_le_witness_count hx hi
  have hs := full_square_budget hprime hpi hx hi
  have hl := hlower i x hx hi
  have hu := hupper i x hx hi
  have hweight : 0 < weight i := by exact_mod_cast (window_arithmetic i).2.2.1
  have hnet : 2*(((windowTerms i).net : ℚ):ℝ)*countScale x ≤ weight i * (witnessSet x).ncard := by
    simp only [WindowTerms.net, Rat.cast_sub]
    linarith only [hl, hu, hs, hsum]
  have hd := (div_le_iff₀ hweight).mpr ((mul_comm (weight i) _ ▸ hnet) :
    2*(((windowTerms i).net : ℚ):ℝ)*countScale x ≤ (witnessSet x).ncard * weight i)
  simp only [WindowTerms.multiplicity, Rat.cast_div, Rat.cast_mul, Rat.cast_ofNat]
  convert hd using 1; ring

theorem count_floor_of_sieve_bounds (hprime : PrimeSquareIntervalInput) (hpi : PrimeCountingInput)
    (hlower : LowerSieveInput) (hupper : UpperDeletionInput) {x : ℝ}
    (hx : 1 ≤ x) (hs : windowStart ≤ X x) :
    (48534/1000000 : ℝ)*countScale x < (witnessSet x).ncard :=
  count_floor_of_windows (count_input_of_sieve_bounds hprime hpi hlower hupper) hx hs

/-- The strengthened square estimate also improves the conditional W1–W8 count. -/
theorem improved_count_floor (hprime : PrimeSquareIntervalInput) (hpi : PrimeCountingInput)
    (hlower : LowerSieveInput) (hupper : UpperDeletionInput) {x : ℝ}
    (hx : 1 ≤ x) (hs : windowStart ≤ X x) :
    (4862440/100000000 : ℝ)*countScale x < (witnessSet x).ncard := by
  obtain ⟨i,hi⟩ := windows_cover hs
  have hp := mul_lt_mul_of_pos_right (improved_net_margin i) (scale_pos hx hs)
  have hw : 0 < weight i := by exact_mod_cast (window_arithmetic i).2.2.1
  apply (mul_lt_mul_left hw).mp
  linarith only [hp, hlower i x hx hi, hupper i x hx hi, square_deletion_bound hprime hpi hx hi,
    weighted_expression_le_witness_count hx hi]

end Subcubic.Pass96
