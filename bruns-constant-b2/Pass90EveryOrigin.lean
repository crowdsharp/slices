import Pass90PrintedReserve
import Pass88Complete

namespace TwinBrunSieve.Certificate90
open Certificate53 Certificate69 Certificate70 Certificate73 Certificate74 Certificate76 Certificate79 Certificate88
open private twin_count_le_length from Pass90AllStarts

theorem printed_bound_every_origin {x y : ℝ} (hx : 0≤x) (hy : 500000000000≤y) :
    ((twinPrimeCount (x+y)-twinPrimeCount x : ℕ):ℝ) < 8*twinConstant*y/printedDenominator y := by
  let D := printedDenominator y
  let e := 700*y^(-(1/5:ℝ))
  let A := 8*twinConstant*y
  have hy0 : 0<y := by linarith
  have he : 0<e := mul_pos (by norm_num) (Real.rpow_pos_of_pos hy0 _)
  have hD : 0<D := printed_denominator_positive hy
  have hD1 : 0<D+e := add_pos hD he
  have hQ := cutoff_ge_three hy
  have hS := (denominator_transfer_iff (show siftingScale≤y by unfold siftingScale; linarith) hD1).mpr
    (printed_reserve hy)
  have hcount := all_starts_exact_correction (x:=x) (by linarith : 0≤y) hQ
  have hsmall := smallTwin_correction_le_count (x:=x) (y:=y) hQ
  have hc : (1:ℝ)+((smallTwinPrimeInterval x y (siftingCutoff y)).card:ℝ) ≤ (twinPrimeCount (siftingCutoff y):ℝ) := by exact_mod_cast hsmall
  have hr : 1≤Real.sqrt y := (Real.le_sqrt (by norm_num) hy0.le).mpr (by linarith)
  have hcut : siftingCutoff y ≤ Real.sqrt y := by
    rw [siftingCutoff,← Real.sqrt_eq_rpow]
    apply Real.sqrt_le_sqrt
    exact div_le_self hy0.le (by norm_num [siftingScale])
  have hshort := twin_count_le_length (show 0≤siftingCutoff y by linarith)
  have hdiff : ((twinPrimeCount (x+y)-twinPrimeCount x:ℕ):ℝ) < A/(D+e)+2*Real.sqrt y := by
    rw [twinPrimeCount_difference hx hy0.le]
    change intervalSieveBound (siftingCutoff y) y ≤ A/(D+e) at hS
    split_ifs at hcount <;> linarith only [hcount,hS,hc,hr,hcut,hshort]
  have hreserve : 2*Real.sqrt y*(D*(D+e)) < A*e := printed_origin_cost hy
  apply hdiff.trans
  change A/(D+e)+2*Real.sqrt y < A/D
  apply (lt_div_iff₀ hD).2
  rw [add_mul,div_mul_eq_mul_div,← lt_sub_iff_add_lt]
  apply (div_lt_iff₀ hD1).2
  nlinarith only [hreserve]

end TwinBrunSieve.Certificate90
