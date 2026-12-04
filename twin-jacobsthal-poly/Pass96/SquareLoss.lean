import Pass96.SquareCertificates
import Pass96.WeightedCount

namespace Subcubic.Pass96
open Pass95 Oppermann
open scoped BigOperators

private theorem shifted_coefficient {i : Fin 8} {x : ℝ} (hi : inWindow i (X x)) :
    (222/100)/((level i x-1)*Real.log (level i x-1)) ≤
      ((222/100)/(siftExponent i*(zFloor i-2)))/Real.log (X x) := by
  obtain ⟨hz,_,_⟩ := square_lower_endpoints i hi
  obtain ⟨hzf,_,_,he⟩ := square_parameter_bounds i
  have hX : 1 < X x := lt_of_lt_of_le (by norm_num [windowStart]) (window_start_le hi)
  have hl := Real.log_pos hX
  have hzbig := window_sifting_level i hi
  have hzl : 1 ≤ Real.log (level i x) := (log_gt_one_of_four_le (by
    linarith only [hzbig] : 4 ≤ level i x)).le
  have hp := shifted_prime_square_normalization (z := level i x) (z₀ := zFloor i)
    (l₀ := 1) hzf hz (by norm_num) hzl (by linarith only [hzf])
  have heq : (zFloor i-1)*(1-1/((zFloor i-1)*1)) = zFloor i-2 := by
    field_simp [show zFloor i-1 ≠ 0 by linarith only [hzf]]; ring
  rw [heq, show Real.log (level i x) = siftExponent i * Real.log (X x) from
    Real.log_rpow (lt_trans (by norm_num) hX) _] at hp
  apply (le_div_iff₀ hl).mpr
  have hm := mul_le_mul_of_nonneg_left hp (by positivity : 0 ≤ (222/100)/siftExponent i)
  have hc : (222/100)/((level i x-1)*Real.log (level i x-1)) * Real.log (X x) =
      ((222/100)/siftExponent i) * (siftExponent i * Real.log (X x) /
        ((level i x-1)*Real.log (level i x-1))) := by
    simp only [div_eq_mul_inv]
    calc
      _ = (siftExponent i)⁻¹ * siftExponent i *
        ((222*(100:ℝ)⁻¹)*((level i x-1)*Real.log (level i x-1))⁻¹*Real.log (X x)) := by
          rw [inv_mul_cancel₀ he.ne',one_mul]
      _ = _ := by ring
  rw [hc]
  exact hm.trans_eq (by simp only [div_eq_mul_inv, mul_inv_rev]; ring)

private theorem sqrt_to_derivative {i : Fin 8} {x : ℝ} (hx : 1 ≤ x) (hi : inWindow i (X x)) :
    Real.sqrt (U x) ≤ rho / ((9/4)*rootFloor i) * derivative x := by
  have hs := window_start_le hi
  have hb := base_large hx hs
  have hX : 0 < X x := Real.rpow_pos_of_pos (by linarith) _
  have hrat := uniform_power_endpoint_ratio hb (by norm_num : (9/4:ℝ)≤5/2)
  have hU := (div_lt_iff₀ hX).mp hrat
  have hsqrt : Real.sqrt (U x) ≤ rho * Real.sqrt (X x) := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨mul_nonneg (by norm_num [rho]) (Real.sqrt_nonneg _), ?_⟩
    rw [mul_pow, Real.sq_sqrt hX.le]
    exact hU.le.trans (mul_le_mul_of_nonneg_right (by norm_num [rho]) hX.le)
  have hprod : Real.sqrt (X x) * X x ^ (1/18:ℝ) = x^((9/4:ℝ)-1) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hX, X, ← Real.rpow_mul (by linarith : 0 ≤ x)]
    norm_num
  have hr := (square_lower_endpoints i hi).2.1
  have hf := mul_le_mul_of_nonneg_left hr (Real.sqrt_nonneg (X x))
  rw [hprod] at hf
  have hpos := (square_parameter_bounds i).2.1
  apply hsqrt.trans
  have hh := mul_le_mul_of_nonneg_left hf (by norm_num [rho] : 0 ≤ rho)
  calc
    rho * Real.sqrt (X x) ≤ (rho*x^((9/4:ℝ)-1))/rootFloor i := by
      apply (le_div_iff₀ hpos).mpr
      simpa only [mul_assoc] using hh
    _ = _ := by unfold derivative; ring

theorem square_deletion_bound (hprime : PrimeSquareIntervalInput) (hpi : PrimeCountingInput)
    {i : Fin 8} {x : ℝ} (hx : 1 ≤ x) (hi : inWindow i (X x)) :
    squareDeletion i x ≤ weight i * squareCoefficient i * countScale x := by
  have hs := window_start_le hi
  have hb := base_large hx hs
  have hX : 1 < X x := lt_of_lt_of_le (by norm_num [windowStart]) hs
  have hw : 2 ≤ U x - X x := uniform_power_interval_width hb (by norm_num)
  have hz : 13 ≤ level i x := le_trans (by norm_num) (window_sifting_level i hi).le
  have hL := Real.log_pos hX
  have hlog := (square_lower_endpoints i hi).2.2
  have hlpos := (square_parameter_bounds i).2.2.1
  have hmain := full_square_loss_from_divisibility hprime hpi (by linarith only [hw,hX] : 1 < U x)
    hz (Nat.cast_nonneg (board x).card)
    (by intro a ha
        exact_mod_cast (show (0:ℝ)<a from (by linarith only [hX] : 0 < X x).trans
          (mem_powerOddInterval.mp ha).1.1))
    (fun a ha => (mem_powerOddInterval.mp ha).1.2) (by
      intro p hp
      have hpp := (mem_primeWindow.mp hp).1
      have hpz := (mem_primeWindow.mp hp).2.1
      have hne : p ≠ 2 := by intro h; subst p; norm_num at hpz; linarith only [hpz,hz]
      have h := (abs_lt.mp (oddRealInterval_divisibility_error (d := p^2) hX.le hw
        (hpp.odd_of_ne_two hne).pow)).2
      push_cast at h
      change ((divisibleSet (oddRealInterval (X x) (U x)) (p^2)).card : ℝ) <
        ((oddRealInterval (X x) (U x)).card : ℝ)/(p:ℝ)^2 + 1
      linarith only [h])
  have hquot := shifted_coefficient hi
  have hz1 : 1 < level i x - 1 := by linarith only [hz]
  have hcoefpos := Real.log_pos hz1
  have hrecip := mul_le_mul (board_card_bounds hx hs).2 hquot
    (by positivity) (by have hd := Real.rpow_pos_of_pos (by linarith only [hx] : 0 < x) ((9/4:ℝ)-1)
                        unfold derivative rho; positivity)
  have hsqr := sqrt_to_derivative hx hi
  have ht := sqrt_prime_count_expression_le hX (by linarith only [hw] : X x ≤ U x)
  have hf := add_le_add_left (div_le_div_of_nonneg_left (by norm_num : (0:ℝ)≤3) hlpos hlog) 1
  have hroot := (square_parameter_bounds i).2.1
  have hdpos : 0 < derivative x := mul_pos (by norm_num) (Real.rpow_pos_of_pos (by linarith only [hx]) _)
  have hrhop : 0 < rho := by norm_num [rho]
  have htail := mul_le_mul (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hsqr (by norm_num : (0:ℝ) ≤ 2)) hL.le) hf
    (by positivity) (by positivity)
  have hfull := hmain.le.trans (add_le_add hrecip (ht.trans htail))
  have hraw : (∑ p ∈ primeSquareWindow (level i x) (U x),
      ((divisibleSet (board x) (p^2)).card : ℝ)) ≤ squareCoefficient i * countScale x := by
    apply hfull.trans_eq
    unfold squareCoefficient countScale derivative X
    ring
  have hweight : 0 < weight i := by exact_mod_cast (window_arithmetic i).2.2.1
  exact (mul_le_mul_of_nonneg_left hraw hweight.le).trans_eq (mul_assoc _ _ _).symm

theorem full_square_budget (hprime : PrimeSquareIntervalInput) (hpi : PrimeCountingInput)
    {i : Fin 8} {x : ℝ} (hx : 1 ≤ x) (hi : inWindow i (X x)) :
    squareDeletion i x ≤ 2 * ((windowTerms i).squareLoss : ℝ) * countScale x :=
  (square_deletion_bound hprime hpi hx hi).trans
    (mul_le_mul_of_nonneg_right (square_numeric i) (scale_pos hx (window_start_le hi)).le)

end Subcubic.Pass96
