import TwinJacobsthal.Pass165EndpointTransfer
import TwinJacobsthal.Pass109Mass

namespace TwinJacobsthal.Pass167
open Pass100Replay Pass127
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 7000000

/-- Finite Abel summation uses the range of the prime-log error once over an interval. -/
theorem reciprocal_error_difference_nat {n m : ℕ} (hnm : n ≤ m) {a b : ℝ}
    (hE : ∀ N : ℕ, n+2 ≤ N → N ≤ m+2 → a ≤ primeLogError N ∧ primeLogError N ≤ b) :
    (primeReciprocalPartial (m+3)-Real.log (Real.log (m+2:ℕ))) -
      (primeReciprocalPartial (n+3)-Real.log (Real.log (n+2:ℕ))) ≤
        (b-a)/Real.log (n+2:ℕ) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hnm
  have hsum : (∑ i ∈ Finset.range k, primeReciprocalAbelTerm (n+i)) ≤
      b*(1/Real.log (n+2:ℕ)-1/Real.log (n+k+2:ℕ)) := by
    rw [← reciprocalLogWeight_sum,Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i hi
    have hh := hE (n+i+2) (by omega) (by have := Finset.mem_range.mp hi; omega)
    have hc := (reciprocalLogCorrection_sharp_bounds (n+i)).2
    unfold primeReciprocalAbelTerm
    linarith only [mul_le_mul_of_nonneg_right hh.2 (reciprocalLogWeight_nonneg (n+i)),hc]
  have hN : 0 < Real.log (n+2:ℕ) :=
    Real.log_pos (by exact_mod_cast (show 1 < n+2 by omega))
  have hM : 0 < Real.log (n+k+2:ℕ) :=
    Real.log_pos (by exact_mod_cast (show 1 < n+k+2 by omega))
  rw [primeReciprocal_abel_identity,primeReciprocal_abel_identity,Finset.sum_range_add]
  have hlo := div_le_div_of_nonneg_right (hE (n+2) le_rfl (by omega)).1 hN.le
  have hhi := div_le_div_of_nonneg_right (hE (n+k+2) (by omega) le_rfl).2 hM.le
  simp only [div_eq_mul_inv,one_mul] at hsum hlo hhi ⊢
  linarith only [hlo,hhi,hsum]

private theorem ceil_indices {x : ℝ} (hx : 3 ≤ x) :
    let n := ⌈x⌉₊-3
    n+3=⌈x⌉₊ ∧ x-1 ≤ ((n+2:ℕ):ℝ) ∧ ((n+2:ℕ):ℝ) ≤ x := by
  dsimp
  have hceil : 3 ≤ ⌈x⌉₊ := by exact_mod_cast hx.trans (Nat.le_ceil x)
  have h : ⌈x⌉₊-3+3=⌈x⌉₊ := by omega
  refine ⟨h, ?_, ?_⟩
  · have h' := Nat.le_ceil x
    rw [← h] at h'
    push_cast at h' ⊢
    linarith
  · have h' := Nat.ceil_lt_add_one (by linarith : 0 ≤ x)
    rw [← h] at h'
    push_cast at h' ⊢
    linarith

/-- The upper estimate for the reciprocal-mass error between two real cutoffs. -/
theorem reciprocal_error_difference {x y a b : ℝ} (hx : 3 ≤ x) (hxy : x ≤ y)
    (hE : ∀ N : ℕ, x-1 ≤ (N:ℝ) → a ≤ primeLogError N ∧ primeLogError N ≤ b) :
    primeReciprocalError y-primeReciprocalError x ≤
      (b-a+1/(x-1))/Real.log (x-1) := by
  let n := ⌈x⌉₊-3
  let m := ⌈y⌉₊-3
  obtain ⟨hn,hnx,hxn⟩ := ceil_indices hx
  obtain ⟨hm,hmy,hym⟩ := ceil_indices (hx.trans hxy)
  change n+3=⌈x⌉₊ at hn
  change m+3=⌈y⌉₊ at hm
  change x-1≤((n+2:ℕ):ℝ) at hnx
  change ((n+2:ℕ):ℝ)≤x at hxn
  change ((m+2:ℕ):ℝ)≤y at hym
  have hnm : n ≤ m := Nat.sub_le_sub_right (Nat.ceil_mono hxy) _
  have hC (N : ℕ) (hN : n+2 ≤ N) := hE N (hnx.trans (by exact_mod_cast hN))
  have hab : 0 ≤ b-a := sub_nonneg.mpr ((hC (n+2) le_rfl).1.trans (hC (n+2) le_rfl).2)
  have ha := reciprocal_error_difference_nat hnm (fun N hN _ => hC N hN)
  have hLogN : 0 < Real.log (n+2:ℕ) :=
    Real.log_pos (by exact_mod_cast (show 1 < n+2 by omega))
  have hLogM : 0 < Real.log (m+2:ℕ) :=
    Real.log_pos (by exact_mod_cast (show 1 < m+2 by omega))
  have hX := (log_log_unit_increment_sharp
    (show (1:ℝ) < (n+2:ℕ) by linarith) hxn (by linarith : x ≤ ((n+2:ℕ):ℝ)+1)).2
  have hY : 0 ≤ Real.log (Real.log y)-Real.log (Real.log (m+2:ℕ)) :=
    sub_nonneg.mpr (Real.log_le_log hLogM
      (Real.log_le_log (by linarith : (0:ℝ) < (m+2:ℕ)) hym))
  have hi := one_div_le_one_div_of_le (by linarith : (0:ℝ) < x-1) hnx
  have hLogX : 0 < Real.log (x-1) := Real.log_pos (by linarith)
  have hLog := Real.log_le_log (by linarith : (0:ℝ) < x-1) hnx
  have hD := div_le_div_of_nonneg_left (add_nonneg hab (one_div_nonneg.mpr (by linarith : 0 ≤ x-1)))
    hLogX hLog
  unfold primeReciprocalError primeReciprocalSum
  rw [← hn,← hm]
  have he := div_le_div_of_nonneg_right (add_le_add_left hi (b-a)) hLogN.le
  have hX' : Real.log (Real.log x)-Real.log (Real.log (n+2:ℕ)) ≤
      (1/(n+2:ℕ):ℝ)/Real.log (n+2:ℕ) := by
    exact hX
  linarith only [ha,hX',hY,he,hD,show ((b-a+1/(n+2:ℕ))/Real.log (n+2:ℕ):ℝ) =
    (b-a)/Real.log (n+2:ℕ)+(1/(n+2:ℕ))/Real.log (n+2:ℕ) by ring]

/-- The quadratic sieve-density ratio with a single relative error allowance. -/
theorem normalized_density_ratio_of_difference {x y d K : ℝ} (hx : 3 < x) (hy : 3 < y)
    (hd : primeReciprocalError y-primeReciprocalError x+1/(x-1) ≤ d)
    (hK : Real.exp (2*d)*(1+1/(x-2)) ≤ K) :
    sieveV x/sieveV y ≤ K*(Real.log y/Real.log x)^2 := by
  have hx' : 1 < x := by linarith
  have hy' : 1 < y := by linarith
  have hM : mertensProduct x*Real.log x ≤ Real.exp d*(mertensProduct y*Real.log y) := by
    have h := Real.exp_le_exp.mpr (show Real.log (mertensProduct x*Real.log x) ≤
        d+Real.log (mertensProduct y*Real.log y) by
      linarith only [(mertens_prime_reciprocal_error_bounds hx').2,
        (mertens_prime_reciprocal_error_bounds hy').1,hd])
    simpa only [Real.exp_add,Real.exp_log (mertensProduct_log_pos hx'),
      Real.exp_log (mertensProduct_log_pos hy')] using h
  have hs := pow_le_pow_left₀ (mertensProduct_log_pos hx').le hM 2
  rw [mul_pow (Real.exp d), sq (Real.exp d),← Real.exp_add,← two_mul] at hs
  have hn : 3 ≤ ⌈x⌉₊ := by exact (show 3 < ⌈x⌉₊ from Nat.lt_ceil.mpr hx).le
  have hm : 3 ≤ ⌈y⌉₊ := by exact (show 3 < ⌈y⌉₊ from Nat.lt_ceil.mpr hy).le
  have hN := Nat.le_ceil x
  have hp : 0 < ((⌈x⌉₊:ℕ):ℝ)-2 := by linarith
  have hT : twinPrimePartialProduct ⌈x⌉₊ ≤ (1+1/(x-2))*twinPrimePartialProduct ⌈y⌉₊ := by
    have ha : twinPrimePartialProduct ⌈x⌉₊ ≤
        (1+1/(((⌈x⌉₊:ℕ):ℝ)-2))*twinPrimePartialProduct ⌈y⌉₊ := by
      have h := (twinPrimeConstant_partial_bounds hn).1.trans
        (twinPrimeConstant_partial_bounds hm).2
      have h' := (div_le_iff₀ (show 0 < ((⌈x⌉₊:ℕ):ℝ)-1 by linarith)).mp h
      refine ((le_div_iff₀ hp).mpr h').trans_eq ?_
      field_simp
      ring
    have hb := one_div_le_one_div_of_le (by linarith : (0:ℝ) < x-2)
      (by linarith : x-2 ≤ ((⌈x⌉₊:ℕ):ℝ)-2)
    exact ha.trans (mul_le_mul_of_nonneg_right (add_le_add_left hb 1) (twinPrimePartialProduct_pos _).le)
  have hpos : 0 < Real.log x := Real.log_pos hx'
  have hnorm : sieveV x*(Real.log x)^2 ≤ K*(sieveV y*(Real.log y)^2) := by
    have hprod : 0 ≤ (1+1/(x-2))*twinPrimePartialProduct ⌈y⌉₊ :=
      mul_nonneg (add_nonneg (by norm_num) (one_div_nonneg.mpr (by linarith)))
        (twinPrimePartialProduct_pos _).le
    have h := mul_le_mul hT hs (sq_nonneg _) hprod
    have h' := mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 12)
    have hk := mul_le_mul_of_nonneg_right hK (mul_nonneg (sieveV_pos y).le (sq_nonneg (Real.log y)))
    refine (le_trans ?_ hk)
    rw [sieveV_factorization hx,sieveV_factorization hy]
    convert h' using 1 <;> ring
  apply (div_le_iff₀ (sieveV_pos y)).mpr
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos hpos)
  convert hnorm using 1
  field_simp [hpos.ne']
  ring

end
end TwinJacobsthal.Pass167
