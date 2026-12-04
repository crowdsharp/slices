import Pass104.PrimeCount
import Subcubic.ElementaryPrimeSquareTail

namespace Subcubic.Pass104
open Pass95 Pass96 Oppermann Finset
open scoped BigOperators

noncomputable def zMin (i : Fin 8) : ℝ := if i.val=7 then 10^20 else zFloor i

noncomputable def squareFactor (i : Fin 8) : ℝ :=
  rho/2*(50/(siftExponent i*(zMin i-2)))+7*rho/((9/4)*rootFloor i)

private theorem zMin_le {i : Fin 8} {x : ℝ} (hi : inWindow i (X x)) : zMin i≤level i x := by
  by_cases h : i.val=7
  · have hi7 : i=7 := Fin.ext h
    subst i
    have hb := (lt_fractional_power_of_power_lt (u := (10:ℝ)^750) (p := (10:ℝ)^20) (m := 10) (n := 81)
      (by norm_num) (by norm_num) (by norm_num)).le
    norm_num only [Nat.cast_ofNat] at hb
    change (10:ℝ)^20≤(X x)^(10/81:ℝ)
    apply le_trans _ (Real.rpow_le_rpow (by positivity : (0:ℝ)≤10^750) (show (10:ℝ)^750≤X x from hi) (by norm_num : (0:ℝ)≤10/81))
    norm_num only [Nat.cast_ofNat] at *
    exact hb
  · simpa only [zMin,if_neg h] using (square_lower_endpoints i hi).1

private theorem reciprocal_loss {i : Fin 8} {x : ℝ} (hi : inWindow i (X x)) :
    1/(level i x-2) ≤ (50/(siftExponent i*(zMin i-2)))/Real.log (X x) := by
  let z := level i x
  let m := zMin i
  have hm : 2<m := by fin_cases i <;> norm_num [m,zMin,zFloor]
  have hz : m≤z := zMin_le hi
  have hm0 : 0<m := by linarith
  have hz0 : 0<z := hm0.trans_le hz
  have ha := (square_parameter_bounds i).2.2.2
  have hX : 1<X x := lt_of_lt_of_le (by norm_num [windowStart]) (window_start_le hi)
  have hl := Real.log_pos hX
  have hu : m≤(10:ℝ)^20 := by fin_cases i <;> norm_num [m,zMin,zFloor]
  have hlogm := Real.log_le_log hm0 hu
  rw [Real.log_pow] at hlogm; norm_num only [Nat.cast_ofNat] at hlogm
  have h50 : Real.log m≤50 := by linarith only [hlogm,rankin_log_ten_bounds.2]
  have h := Real.log_le_sub_one_of_pos (div_pos hz0 hm0)
  rw [Real.log_div hz0.ne' hm0.ne'] at h
  have haux : Real.log z≤50*(z/m) := by
    have h1 := (one_le_div hm0).mpr hz
    linarith only [h,h50,h1]
  have heq : Real.log z=siftExponent i*Real.log (X x) := Real.log_rpow (by linarith) _
  have hn := mul_le_mul_of_nonneg_right haux (show 0≤m-2 by linarith)
  have hprod : (z/m)*(m-2) ≤ z-2 := by
    have h1 := (one_le_div hm0).mpr hz
    have hcancel := div_mul_cancel₀ z hm0.ne'
    linarith only [h1,hcancel]
  rw [heq] at hn
  apply (le_div_iff₀ hl).mpr
  apply (le_div_iff₀ (mul_pos ha (show 0<m-2 by linarith))).mpr
  change (1/(z-2)*Real.log (X x))*(siftExponent i*(m-2))≤50
  rw [show 1/(z-2)*Real.log (X x)*(siftExponent i*(m-2))=
    (siftExponent i*Real.log (X x)*(m-2))/(z-2) by ring]
  apply (div_le_iff₀ (by linarith : 0<z-2)).mpr
  linarith only [hn,hprod]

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


theorem square_deletion {i : Fin 8} {x : ℝ} (hx : 1≤x) (hi : inWindow i (X x)) :
    squareDeletion i x ≤ weight i * squareFactor i * countScale x := by
  classical
  have hs := window_start_le hi
  have hb := base_large hx hs
  have hX : 1<X x := lt_of_lt_of_le (by norm_num [windowStart]) hs
  have hw : 2≤U x-X x := uniform_power_interval_width hb (by norm_num)
  have hz : 13≤level i x := le_trans (by norm_num) (window_sifting_level i hi).le
  have hL := Real.log_pos hX
  let A := board x
  let z := level i x
  let y := Real.sqrt (U x)
  have hcount := prime_count (z := z) hs (Real.sqrt_le_sqrt (show X x≤U x by linarith only [hw]))
  have hdiv (p : ℕ) (hp : p∈primeWindow z y) :
      ((divisibleSet A (p^2)).card:ℝ)≤(A.card:ℝ)/(p:ℝ)^2+1 := by
    have hpp := (mem_primeWindow.mp hp).1
    have hpz := (mem_primeWindow.mp hp).2.1
    have hne : p≠2 := by intro h; subst p; change level i x≤(2:ℕ) at hpz; norm_num at hpz; linarith
    have h := (abs_lt.mp (oddRealInterval_divisibility_error (d := p^2) hX.le hw
      (hpp.odd_of_ne_two hne).pow)).2
    push_cast at h
    change ((divisibleSet (oddRealInterval (X x) (U x)) (p^2)).card:ℝ) ≤
      ((oddRealInterval (X x) (U x)).card:ℝ)/(p:ℝ)^2+1
    linarith only [h]
  have hr := prime_square_window_elementary (y := y) (show 2<z by dsimp [z]; linarith only [hz])
  have hsum := Finset.sum_le_sum hdiv
  have hid : (∑ p ∈ primeWindow z y, ((A.card:ℝ)/(p:ℝ)^2+1)) =
      (A.card:ℝ)*(∑ p ∈ primeWindow z y, 1/(p:ℝ)^2)+(primeWindow z y).card := by
    simp only [Finset.sum_add_distrib,div_eq_mul_inv,one_mul,← Finset.mul_sum]
    simp
  rw [hid] at hsum
  have hrec := hr.trans (reciprocal_loss hi)
  have hmain := mul_le_mul (board_card_bounds hx hs).2 hrec
    (Finset.sum_nonneg (fun _ _ => by positivity))
    (by have hd := Real.rpow_pos_of_pos (by linarith only [hx] : 0 < x) ((9/4:ℝ)-1)
        unfold derivative rho; positivity)
  have htail := div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (sqrt_to_derivative hx hi) (by norm_num : (0:ℝ)≤7)) hL.le
  have hfull := hsum.trans (add_le_add hmain (hcount.trans htail))
  have hraw : (∑ p ∈ primeSquareWindow (level i x) (U x),
      ((divisibleSet (board x) (p^2)).card:ℝ)) ≤ squareFactor i*countScale x := by
    rw [full_square_loss_eq_strict (show 0≤U x by linarith only [hX,hw])
      (by intro a ha; exact_mod_cast (show (0:ℝ)<a from (by linarith only [hX] : 0<X x).trans
        (mem_powerOddInterval.mp ha).1.1)) (fun a ha => (mem_powerOddInterval.mp ha).1.2)]
    apply hfull.trans_eq
    unfold squareFactor countScale derivative X
    ring
  have hweight : 0<weight i := by exact_mod_cast (window_arithmetic i).2.2.1
  exact (mul_le_mul_of_nonneg_left hraw hweight.le).trans_eq (mul_assoc _ _ _).symm

end Subcubic.Pass104
