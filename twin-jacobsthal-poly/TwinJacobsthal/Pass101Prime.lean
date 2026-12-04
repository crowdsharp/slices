import TwinJacobsthal.Pass101Fraction

open scoped BigOperators
open TwinJacobsthal.Pass100
namespace TwinJacobsthal.Pass101
noncomputable section
set_option maxHeartbeats 2400000

theorem valuation_bound (N k : ℕ) {p : ℕ} (hp : p.Prime) (hN : p≤N) :
    (N:ℝ)/p+(N:ℝ)*primePowerTailWeight p k ≤
      ((N.factorial).factorization p:ℝ)+(k:ℝ)+roundBound N p := by
  have h := Finset.sum_le_sum (s:=Finset.range k) (fun i _ =>
    real_div_le_nat_div_add_one N (p^(i+2)) (pow_pos hp.pos _))
  simp only [Nat.cast_pow, Finset.sum_add_distrib, Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_one] at h
  have hv := factorial_primePower_floor_sum_le N (k+1) hp
  rw [Finset.sum_range_succ'] at hv
  simp only [zero_add,pow_one] at hv
  have hv' : (∑ i ∈ Finset.range k, ((N/p^(i+2):ℕ):ℝ))+(N/p:ℕ) ≤ (N.factorial).factorization p := by
    exact_mod_cast hv
  unfold primePowerTailWeight
  rw [Finset.mul_sum]
  simp only [mul_one_div]
  linarith only [h,hv',first_floor N p hp.pos hN]

theorem fractional_factorial (N : ℕ) (depth : ℕ → ℕ) :
    (N:ℝ)*((∑ p ∈ (N+1).primesBelow, Real.log (p:ℝ)/p)+
      ∑ p ∈ (N+1).primesBelow, primePowerTailWeight p (depth p)*Real.log p)≤
      Real.log (N.factorial:ℝ)+
        (∑ p ∈ (N+1).primesBelow, (depth p:ℝ)*Real.log p)+
        ∑ p ∈ (N+1).primesBelow,roundBound N p*Real.log p := by
  rw [mul_add,Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib,
    log_factorial_eq_prime_factorization,← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro p hp
  have hprime := (Nat.mem_primesBelow.mp hp).2
  have hl := Real.log_nonneg (show (1:ℝ)≤p by exact_mod_cast hprime.one_lt.le)
  convert mul_le_mul_of_nonneg_right (valuation_bound N (depth p) hprime (by
    have := (Nat.mem_primesBelow.mp hp).1; omega)) hl using 1 <;> ring

private def small : Finset ℕ := {2,3,5,7,11,13,17,19,23,29,31}
private def depth (p : ℕ) : ℕ := if p=2 then 16 else if p=3 then 10 else if p=5 then 6 else if p=7 then 5 else if p=11 then 4 else if p=13 then 3 else if p=17 then 3 else if p=19 then 3 else if p=23 then 2 else if p=29 then 2 else if p=31 then 2 else 0

private theorem logfac_upper {N : ℕ} (hN : 1≤N) :
    Real.log (N.factorial:ℝ)≤(N:ℝ)*Real.log N-N+Real.log N+1 := by
  induction N,hN using Nat.le_induction with
  | base => norm_num
  | succ N hN ih =>
    have hn : (0:ℝ)<N := by exact_mod_cast (show 0<N by omega)
    have hn1 : (0:ℝ)<(N:ℝ)+1 := by linarith
    have hd := Real.one_sub_inv_le_log_of_pos (div_pos hn1 hn)
    rw [Real.log_div hn1.ne' hn.ne'] at hd
    have he : 1-(((N:ℝ)+1)/N)⁻¹=1/((N:ℝ)+1) := by field_simp
    rw [he] at hd
    have hm := (div_le_iff₀ hn1).mp hd
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one,
      Real.log_mul hn1.ne' (by exact_mod_cast Nat.factorial_ne_zero N)]
    nlinarith

theorem prime_log_mass_upper_fractional {N : ℕ} (hN : 360000≤N) :
    (∑ p ∈ (N+1).primesBelow, Real.log (p:ℝ)/p) ≤ Real.log N-929/1000 := by
  let P := (N+1).primesBelow
  have hsub : small ⊆ P := by
    intro p h
    simp only [small,Finset.mem_insert,Finset.mem_singleton] at h
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> exact Nat.mem_primesBelow.mpr ⟨by omega,by decide⟩
  have hnlog (p : ℕ) (hp : p ∈ P) : 0≤Real.log (p:ℝ) :=
    Real.log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primesBelow hp).one_lt.le)
  have hpw := Finset.sum_le_sum_of_subset_of_nonneg
    (f:=fun p => primePowerTailWeight p (depth p)*Real.log p) hsub (fun p hp _ =>
      mul_nonneg (Finset.sum_nonneg (fun _ _ => by positivity)) (hnlog p hp))
  have hround : (∑ p ∈ small,(depth p:ℝ)*Real.log p)=∑ p ∈ P,(depth p:ℝ)*Real.log p := by
    apply Finset.sum_subset hsub
    intro p _ hp
    simp only [small,Finset.mem_insert,Finset.mem_singleton,not_or] at hp
    rcases hp with ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10⟩
    simp [depth,h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10]
  have h20 : ∀ p∈small, Real.log (p:ℝ) ≤ 5*Real.log 2 := by
    intro p hp
    have hle : p≤2^5 := by
      simp only [small,Finset.mem_insert,Finset.mem_singleton] at hp
      omega
    have h := Real.log_le_log (show 0<(p:ℝ) by exact_mod_cast (Nat.prime_of_mem_primesBelow (hsub hp)).pos)
      (show (p:ℝ)≤(2:ℝ)^5 by exact_mod_cast hle)
    simpa using h
  have hr := Finset.sum_le_sum (fun p hp => mul_le_mul_of_nonneg_left (h20 p hp) (Nat.cast_nonneg (depth p)))
  have hs : (∑ p ∈ small, (depth p:ℝ)*(5*Real.log 2)) ≤ 300 := by
    norm_num [small,depth,Finset.sum_insert] <;> linarith [Real.log_two_lt_d9]
  have hrd := hr.trans hs
  rw [hround] at hrd
  have log_bound (p k : ℕ) (h : (2:ℕ)^k ≤ p^256) : (k:ℝ)*Real.log 2 ≤ 256*Real.log p := by
    have he := Real.log_le_log (by positivity : (0:ℝ)<2^k) (show (2:ℝ)^k≤(p:ℝ)^256 by exact_mod_cast h)
    simpa only [Real.log_pow,Nat.cast_ofNat] using he
  have hl3 := log_bound 3 405 (by decide +kernel)
  norm_num only [Nat.cast_ofNat] at hl3
  have hl5 := log_bound 5 594 (by decide +kernel)
  norm_num only [Nat.cast_ofNat] at hl5
  have hl7 := log_bound 7 718 (by decide +kernel)
  norm_num only [Nat.cast_ofNat] at hl7
  have hl11 := log_bound 11 885 (by decide +kernel)
  norm_num only [Nat.cast_ofNat] at hl11
  have hl13 := log_bound 13 947 (by decide +kernel)
  norm_num only [Nat.cast_ofNat] at hl13
  have hl17 := log_bound 17 1046 (by decide +kernel)
  norm_num only [Nat.cast_ofNat] at hl17
  have hl19 := log_bound 19 1087 (by decide +kernel)
  norm_num only [Nat.cast_ofNat] at hl19
  have hl23 := log_bound 23 1158 (by decide +kernel)
  norm_num only [Nat.cast_ofNat] at hl23
  have hl29 := log_bound 29 1243 (by decide +kernel)
  norm_num only [Nat.cast_ofNat] at hl29
  have hl31 := log_bound 31 1268 (by decide +kernel)
  norm_num only [Nat.cast_ofNat] at hl31
  have hw : (725/1000:ℝ) ≤ ∑ p ∈ small, primePowerTailWeight p (depth p)*Real.log p := by
    norm_num [small,depth,primePowerTailWeight,Finset.sum_insert,Finset.sum_range_succ]
    linarith [Real.log_two_gt_d9]
  have hmass := hw.trans hpw
  have htheta := weighted_rounding hN
  have hf := logfac_upper (N:=N) (by omega)
  have hbase := fractional_factorial N depth
  have hn : (360000:ℝ)≤N := by exact_mod_cast hN
  have hlog := Real.log_le_sub_one_of_pos (div_pos (show (0:ℝ)<N by linarith) (by norm_num : (0:ℝ)<131072))
  rw [Real.log_div (by linarith) (by norm_num),show (131072:ℝ)=2^17 by norm_num,Real.log_pow] at hlog
  norm_num only [Nat.cast_ofNat] at hlog
  have hsav : Real.log N+301 ≤ (1/1000:ℝ)*N := by linarith [Real.log_two_lt_d9]
  apply le_of_mul_le_mul_left _ (show (0:ℝ)<N by linarith)
  dsimp [P] at hmass hrd
  linarith only [mul_le_mul_of_nonneg_left hmass (by linarith : (0:ℝ)≤N),htheta,hrd,hbase,hf,hsav]

end
end TwinJacobsthal.Pass101
