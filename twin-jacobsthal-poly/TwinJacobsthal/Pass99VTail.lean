import TwinJacobsthal.Pass97Signed
import TwinJacobsthal.SieveProductLimits

open scoped BigOperators
open Filter Topology
namespace TwinJacobsthal.Pass99
noncomputable section

private theorem weighted_loss (N k : ℕ) (hN : 32 ≤ N) :
    (twinPrimePartialProduct N-twinPrimePartialProduct (N+k))*
      ((N:ℝ)-1)^2*Real.log N ≤ twinPrimePartialProduct N *
      ∑ p ∈ (N+k).primesBelow, Real.log (p:ℝ) := by
  have hn : (32:ℝ) ≤ N := by exact_mod_cast hN
  have hl : 0 ≤ Real.log (N:ℝ) := Real.log_nonneg (by linarith)
  have hP := (twinPrimePartialProduct_pos N).le
  induction k with
  | zero =>
    simp only [Nat.add_zero,sub_self,zero_mul]
    exact mul_nonneg hP (Finset.sum_nonneg (fun p hp => Real.log_nonneg
      (by exact_mod_cast (Nat.prime_of_mem_primesBelow hp).one_lt.le)))
  | succ k ih =>
    let n := N+k
    have hle : N ≤ n := Nat.le_add_right _ _
    have hR : (N:ℝ) ≤ n := by exact_mod_cast hle
    have hpos : 0 < (n:ℝ)-1 := by linarith
    have hstep : twinPrimePartialProduct (n+1) = twinPrimePartialProduct n*twinPrimeFactorNat n := by
      simp only [twinPrimePartialProduct,Finset.prod_range_succ]
    change (twinPrimePartialProduct N-twinPrimePartialProduct (n+1))*_*_ ≤ _*∑ p ∈ (n+1).primesBelow, _
    change (twinPrimePartialProduct N-twinPrimePartialProduct n)*_*_ ≤ _*∑ p ∈ n.primesBelow, _ at ih
    rw [hstep,Nat.primesBelow_succ]
    by_cases hp : n.Prime
    · rw [if_pos hp,Finset.sum_insert (Nat.not_mem_primesBelow _)]
      simp only [twinPrimeFactorNat,if_pos (show n.Prime ∧ 3≤n from ⟨hp,by omega⟩),twinLocalFactor]
      have hsq : ((N:ℝ)-1)^2 ≤ ((n:ℝ)-1)^2 := by
        exact pow_le_pow_left₀ (by linarith) (by linarith) _
      have hv := (div_le_one (sq_pos_of_pos hpos)).mpr hsq
      have ha := mul_le_of_le_one_right (twinPrimePartialProduct_pos n).le hv
      have hb := mul_le_mul_of_nonneg_right (ha.trans (twinPrimePartialProduct_antitone hle)) hl
      have hc := mul_le_mul_of_nonneg_left (Real.log_le_log (by linarith) hR) hP
      rw [div_eq_mul_inv] at hb
      rw [one_div]
      linarith only [ih,hb,hc]
    · simpa only [if_neg hp,twinPrimeFactorNat, hp,false_and,if_false,mul_one] using ih

private theorem dyadic_loss {N : ℕ} (hN : 32 ≤ N) :
    twinPrimePartialProduct N-twinPrimePartialProduct (N+N) ≤
      twinPrimePartialProduct N*3/((N:ℝ)*Real.log N) := by
  have hn : (32:ℝ) ≤ N := by exact_mod_cast hN
  have hl : 0 < Real.log (N:ℝ) := Real.log_pos (by linarith)
  have hp := (twinPrimePartialProduct_pos N).le
  have hsum := prime_log_sum_le_log_four (N+N)
  have hsub : (N+N).primesBelow ⊆ (N+N+1).primesBelow := by
    intro p h; exact Nat.mem_primesBelow.mpr ⟨by have := Nat.lt_of_mem_primesBelow h; omega, Nat.prime_of_mem_primesBelow h⟩
  have hh := (Finset.sum_le_sum_of_subset_of_nonneg (f:=fun p : ℕ => Real.log (p:ℝ))
    hsub (fun p h _ => Real.log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primesBelow h).one_lt.le))).trans hsum
  have h := (weighted_loss N N hN).trans (mul_le_mul_of_nonneg_left hh hp)
  push_cast at h
  have h4 : Real.log 4 ≤ (7/5:ℝ) := by
    rw [show (4:ℝ)=2^2 by norm_num,Real.log_pow]
    linarith [Real.log_two_lt_d9]
  have hn0 : (0:ℝ) < N := by linarith
  have hsq : (N:ℝ)^2*(14/5) ≤ 3*((N:ℝ)-1)^2 := by
    nlinarith [mul_nonneg (show (0:ℝ) ≤ N-32 by linarith) (show (0:ℝ) ≤ N by linarith)]
  let D := twinPrimePartialProduct N-twinPrimePartialProduct (N+N)
  apply (le_div_iff₀ (mul_pos hn0 hl)).mpr
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos (show 0<(N:ℝ)-1 by linarith))
  have ha := mul_le_mul_of_nonneg_right h hn0.le
  have hb := mul_le_mul_of_nonneg_left h4 (mul_nonneg hp (sq_nonneg (N:ℝ)))
  have hc := mul_le_mul_of_nonneg_left hsq hp
  linarith only [ha,hb,hc]

private theorem dyadic_tail (k : ℕ) {N : ℕ} (hN : 32 ≤ N) :
    twinPrimePartialProduct N-twinPrimePartialProduct (2^k*N) ≤
      twinPrimePartialProduct N*6/((N:ℝ)*Real.log N) := by
  induction k generalizing N with
  | zero =>
    simp only [pow_zero,one_mul,sub_self]
    have hl : 0 ≤ Real.log (N:ℝ) := Real.log_nonneg (by exact_mod_cast (show 1≤N by omega))
    have hp := twinPrimePartialProduct_pos N
    positivity
  | succ k ih =>
    have hn : (32:ℝ) ≤ N := by exact_mod_cast hN
    have hn0 : (0:ℝ) < N := by linarith
    have hl : 0 < Real.log (N:ℝ) := Real.log_pos (by linarith)
    have h := ih (N:=N+N) (by omega)
    have hNle : N ≤ N+N := by omega
    have hcmp := twinPrimePartialProduct_antitone hNle
    push_cast at h
    have hlog := Real.log_le_log hn0 (show (N:ℝ) ≤ N+N by linarith)
    have hdiv := div_le_div_of_nonneg_left (show 0 ≤ twinPrimePartialProduct (N+N)*6 by have := twinPrimePartialProduct_pos (N+N); positivity)
      (mul_pos (add_pos hn0 hn0) hl)
      (mul_le_mul_of_nonneg_left hlog (add_nonneg hn0.le hn0.le))
    have he : twinPrimePartialProduct (N+N)*6/(((N:ℝ)+N)*Real.log N) =
        twinPrimePartialProduct (N+N)*3/((N:ℝ)*Real.log N) := by ring
    rw [he] at hdiv
    have hb := (h.trans hdiv).trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right hcmp (by norm_num : (0:ℝ)≤3)) (mul_pos hn0 hl).le)
    rw [show 2^(k+1)*N=2^k*(N+N) by ring]
    have ha := dyadic_loss hN
    simp only [div_eq_mul_inv] at ha hb ⊢
    linarith only [hb,ha]

theorem twin_tail_log {N : ℕ} (hN : 32 ≤ N) :
    twinPrimePartialProduct N-twinPrimeConstant ≤
      twinPrimePartialProduct N*6/((N:ℝ)*Real.log N) := by
  have h : twinPrimePartialProduct N-twinPrimePartialProduct N*6/((N:ℝ)*Real.log N) ≤ twinPrimeConstant := by
    apply ge_of_tendsto twinPrimePartialProduct_tendsto
    filter_upwards with m
    have hp := Nat.lt_two_pow_self (n:=m)
    have hle : m ≤ 2^m*N := by
      calc m ≤ 2^m := hp.le
           _ = 2^m*1 := by simp
           _ ≤ _ := Nat.mul_le_mul_left _ (by omega)
    linarith only [twinPrimePartialProduct_antitone hle,dyadic_tail m hN]
  linarith only [h]

theorem V_twin_factor_tail {z : ℝ} (hz : 32 ≤ z) :
    let R := sieveV z/(12*(mertensProduct z)^2)
    0 ≤ R-twinPrimeConstant ∧ R-twinPrimeConstant ≤ R*6/(z*Real.log z) := by
  dsimp only
  rw [sieveV_normalized_eq_twin_partial (by linarith)]
  have hNz := Nat.le_ceil z
  have hN : 32 ≤ ⌈z⌉₊ := by exact_mod_cast hz.trans hNz
  have hden := mul_le_mul hNz (Real.log_le_log (by linarith) hNz)
    (Real.log_nonneg (by linarith)) (Nat.cast_nonneg _)
  exact ⟨sub_nonneg.mpr (twinPrimeConstant_partial_bounds (N:=⌈z⌉₊) (by omega)).2,
    (twin_tail_log hN).trans (div_le_div_of_nonneg_left
      (by have := twinPrimePartialProduct_pos ⌈z⌉₊; positivity)
      (mul_pos (by linarith) (Real.log_pos (by linarith))) hden)⟩

end
end TwinJacobsthal.Pass99
