import TwinJacobsthal.Pass207SmoothCut

open private valuation_fraction_hi depth_cost from TwinJacobsthal.Pass173PrimeLog

namespace TwinJacobsthal.Pass207
open Pass100 Pass100Replay Pass168 Pass173
open scoped BigOperators
noncomputable section
set_option maxRecDepth 25000
set_option maxHeartbeats 6500000

private theorem logfac_support {m N : ℕ} (hm : m≤N) :
    Real.log (m.factorial:ℝ)=∑ p ∈ (N+1).primesBelow,(m.factorial.factorization p:ℝ)*Real.log p := by
  rw [Real.log_nat_eq_sum_factorization]
  apply Finsupp.sum_of_support_subset
  · intro p hp
    have h := Nat.mem_primeFactors.mp (show p ∈ m.factorial.primeFactors from hp)
    have hpm := h.1.dvd_factorial.mp h.2.1
    exact Nat.mem_primesBelow.mpr ⟨by omega,h.1⟩
  · intro p
    simp

private theorem factorial_sum_split (N : ℕ) :
    factorialSum N = ∑ p ∈ (N+1).primesBelow,
      (∑ m ∈ Finset.range N, (m.factorial.factorization p:ℝ))*Real.log p := by
  unfold factorialSum
  rw [Finset.sum_congr rfl (fun m hm => logfac_support (Finset.mem_range.mp hm).le),Finset.sum_comm]
  exact Finset.sum_congr rfl (fun _ _ => (Finset.sum_mul ..).symm)

private theorem twice_range_sum {N : ℕ} (hN : 1≤N) :
    2*(∑ m ∈ Finset.range N, (m:ℝ))=(N:ℝ)*((N:ℝ)-1) := by
  have h := congrArg (fun v : ℕ => (v:ℝ)) (Finset.sum_range_id_mul_two N)
  push_cast [Nat.cast_sub hN] at h
  linarith only [h]

private theorem averaged_valuation_upper {N p : ℕ} (hN : 1≤N) (hp : p.Prime) :
    2*(∑ m ∈ Finset.range N, (m.factorial.factorization p:ℝ))+(N:ℝ)*smoothWeight N p ≤
      (N:ℝ)^2/((p:ℝ)-1) := by
  let c : ℝ := (p:ℝ)*((p:ℝ)-1)
  have hp₁ : 1<(p:ℝ) := by exact_mod_cast hp.one_lt
  have hp₀ := zero_lt_one.trans hp₁
  have hc : 0<c := mul_pos hp₀ (sub_pos.mpr hp₁)
  have hm (m : ℕ) : (m.factorial.factorization p:ℝ)≤((m/p:ℕ):ℝ)+(m:ℝ)/c := by
    have hv := factorial_valuation_le_real_div (m/p) hp
    have hd : ((m/p:ℕ):ℝ)≤(m:ℝ)/p := (le_div_iff₀ hp₀).mpr
      (by exact_mod_cast Nat.div_mul_le_self m p)
    have h := div_le_div_of_nonneg_right hd (sub_pos.mpr hp₁).le
    rw [factorial_valuation_recurrence m hp,Nat.cast_add]
    have he : (m:ℝ)/p/((p:ℝ)-1)=(m:ℝ)/c := by unfold c; rw [div_div]
    linarith only [hv,h,he]
  have hs := Finset.sum_le_sum (s:=Finset.range N) (fun m _ => hm m)
  rw [Finset.sum_add_distrib,← Finset.sum_div] at hs
  have hR : 2*(∑ m ∈ Finset.range N, (m:ℝ))/c≤(N:ℝ)^2/c := by
    apply div_le_div_of_nonneg_right _ hc.le
    rw [twice_range_sum hN]
    nlinarith only [Nat.cast_nonneg (α:=ℝ) N]
  have hfloor := twice_sum_div N p (by omega) hp.pos
  have he : (N:ℝ)^2/p+(N:ℝ)^2/c=(N:ℝ)^2/((p:ℝ)-1) := by
    unfold c
    field_simp [hp₀.ne', (sub_pos.mpr hp₁).ne']
    ring
  have hf : 2*((∑ m ∈ Finset.range N, (m:ℝ))/c)=2*(∑ m ∈ Finset.range N, (m:ℝ))/c := by ring
  linarith only [hs,hR,hfloor,he,hf]

private theorem averaged_valuation_lower {N p : ℕ} (hN : 1≤N) (hp : p.Prime) (k : ℕ) :
    (N:ℝ)^2/p+(N:ℝ)*((N:ℝ)-1)*primePowerTailWeight p k ≤
      2*(∑ m ∈ Finset.range N, (m.factorial.factorization p:ℝ))+(N:ℝ)*smoothWeight N p+2*(N:ℝ)*k := by
  have hm (m : ℕ) : ((m/p:ℕ):ℝ)+(m:ℝ)*primePowerTailWeight p k≤
      (m.factorial.factorization p:ℝ)+k := by
    linarith only [valuation_fraction_hi m k hp]
  have hs := Finset.sum_le_sum (s:=Finset.range N) (fun m _ => hm m)
  simp only [Finset.sum_add_distrib,← Finset.sum_mul,Finset.sum_const,Finset.card_range,nsmul_eq_mul] at hs
  have hF := twice_sum_div N p (by omega) hp.pos
  have hS : 2*(∑ m ∈ Finset.range N, (m:ℝ))*primePowerTailWeight p k =
      (N:ℝ)*((N:ℝ)-1)*primePowerTailWeight p k :=
    congrArg (· * primePowerTailWeight p k) (twice_range_sum hN)
  nlinarith only [hs,hF,hS]

private theorem factorial_average_upper {N : ℕ} (hN : 1≤N) :
    2*factorialSum N+(N:ℝ)*smoothSum N ≤
      (N:ℝ)^2*(∑ p ∈ (N+1).primesBelow, Real.log (p:ℝ)/((p:ℝ)-1)) := by
  rw [factorial_sum_split,smoothSum,Finset.mul_sum,Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro p hp
  have hpr := Nat.prime_of_mem_primesBelow hp
  have h := mul_le_mul_of_nonneg_right (averaged_valuation_upper hN hpr)
    (Real.log_nonneg (show (1:ℝ)≤p by exact_mod_cast hpr.one_le))
  exact le_of_eq_of_le (by ring) (h.trans_eq (by ring))

private theorem factorial_average_lower {N : ℕ} (hN : 1≤N) :
    (N:ℝ)^2*primeLogPartial N+(N:ℝ)*((N:ℝ)-1)*
      (∑ p ∈ (N+1).primesBelow, primePowerTailWeight p (correctionDepth p)*Real.log p) ≤
      2*factorialSum N+(N:ℝ)*smoothSum N+2*(N:ℝ)*
        (∑ p ∈ (N+1).primesBelow, (correctionDepth p:ℝ)*Real.log p) := by
  rw [factorial_sum_split,primeLogPartial,smoothSum]
  simp only [Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro p hp
  have hpr := Nat.prime_of_mem_primesBelow hp
  have h := mul_le_mul_of_nonneg_right (averaged_valuation_lower hN hpr (correctionDepth p))
    (Real.log_nonneg (show (1:ℝ)≤p by exact_mod_cast hpr.one_le))
  exact le_of_eq_of_le (by ring) (h.trans_eq (by ring))

private theorem exp_quarter_index : (32768000000:ℝ)≤Real.exp (97/4) := by
  have h := Real.sum_le_exp_of_nonneg (x:=(97/4:ℝ)) (by norm_num) 36
  norm_num [Finset.sum_range_succ,Nat.factorial] at h
  linarith only [h]

theorem large_index_from_log {N : ℕ} (hlog : 97/4≤Real.log (N:ℝ)) : 32768000000≤N := by
  have hn : (0:ℝ)<N := by
    by_contra! h
    have hz : (N:ℝ)=0 := le_antisymm h (Nat.cast_nonneg _)
    rw [hz,Real.log_zero] at hlog
    norm_num at hlog
  have he := (Real.le_log_iff_exp_le hn).mp hlog
  exact_mod_cast exp_quarter_index.trans he

theorem large_index {N : ℕ} (hlog : 49≤Real.log (N:ℝ)) : 32768000000≤N :=
  large_index_from_log (by linarith only [hlog])

private theorem log_growth {N : ℕ} (hN : 0<N) (hL : 97/4≤Real.log (N:ℝ)) :
    Real.log (N:ℝ)+1≤(N:ℝ)/10^8 := by
  let t := Real.log (N:ℝ)
  have ht : 97/4≤t := hL
  have h := Real.add_one_le_exp (t-97/4)
  have hm := mul_le_mul exp_quarter_index h (by linarith only [ht]) (Real.exp_pos _).le
  rw [← Real.exp_add,show (97/4:ℝ)+(t-97/4)=t by ring,
    Real.exp_log (by exact_mod_cast hN : (0:ℝ)<N)] at hm
  change t+1≤_
  linarith only [ht,hm]

/-- A two-sided bound for the smoothing mass transfers to the prime-log error. -/
theorem prime_log_error_of_smoothed_mass_with_relaxed_log_error {N : ℕ} {a b δ : ℝ}
    (hLarge : 541≤N)
    (hlogSmall : Real.log (N:ℝ)+1≤(N:ℝ)/10000000)
    (hErr : (54098:ℝ)*N≤(N:ℝ)^2*(δ-1/10^6))
    (hm : a*N-4096≤smoothSum N ∧ smoothSum N≤b*N+4096) :
    a-3/2-7557/10000-δ≤primeLogError N ∧
      primeLogError N≤b-3/2-3767681/5000000+δ := by
  have hN1 : 1≤N := by omega
  have hpos : (0:ℝ)<N := by exact_mod_cast (show 0<N by omega)
  have hNpow : (0:ℝ)<(N:ℝ)^2 := sq_pos_of_pos hpos
  obtain ⟨hF₁,hF₂⟩ := abs_le.mp (twice_factorial_sum_bounds hN1)
  have hF := mul_le_mul_of_nonneg_left hlogSmall (show (0:ℝ)≤4*N by positivity)
  obtain ⟨hW₁,hW₂⟩ := hm
  have hWl := mul_le_mul_of_nonneg_left hW₁ hpos.le
  have hWu := mul_le_mul_of_nonneg_left hW₂ hpos.le
  have hθ := factorial_average_upper hN1
  have hψ := factorial_average_lower hN1
  have hDepth := mul_le_mul_of_nonneg_left (depth_cost (show 541≤N by omega)) (show (0:ℝ)≤2*N by positivity)
  have hPowerHi : (∑ p ∈ (N+1).primesBelow,Real.log (p:ℝ)/((p:ℝ)-1))-primeLogPartial N≤7557/10000 := by
    have hc := prime_log_denominator_correction_sum_le_series (N+1).primesBelow
      (fun _ hp => Nat.prime_of_mem_primesBelow hp)
    unfold primeLogPartial
    linarith only [hc,gPrimeLogSum_enclosure.2,Real.log_two_lt_d9,log_three_enclosure_pass34.2]
  have hPowerLo := prime_power_correction_lower (N:=N) (by omega)
  have hcorHi := mul_le_mul_of_nonneg_left hPowerHi hNpow.le
  have hcorLo := mul_le_mul_of_nonneg_left hPowerLo
    (show 0≤(N:ℝ)*((N:ℝ)-1) by nlinarith only [show (1:ℝ)≤N by exact_mod_cast hN1,hpos])
  unfold primeLogError
  constructor
  · apply le_of_mul_le_mul_right _ hNpow
    nlinarith only [hθ,hF₁,hF,hWl,hcorHi,hErr,hNpow.le]
  · apply le_of_mul_le_mul_right _ hNpow
    nlinarith only [hψ,hF₂,hF,hWu,hcorLo,hDepth,hErr,hNpow.le,hpos.le]

theorem prime_log_error_of_smoothed_mass_with_error {N : ℕ} {a b δ : ℝ}
    (hLarge : 541≤N)
    (hlogSmall : Real.log (N:ℝ)+1≤(N:ℝ)/50000000)
    (hErr : (54098:ℝ)*N≤(N:ℝ)^2*(δ-1/10^6))
    (hm : a*N-4096≤smoothSum N ∧ smoothSum N≤b*N+4096) :
    a-3/2-7557/10000-δ≤primeLogError N ∧
      primeLogError N≤b-3/2-3767681/5000000+δ :=
  prime_log_error_of_smoothed_mass_with_relaxed_log_error hLarge
    (by linarith only [hlogSmall,Nat.cast_nonneg (α:=ℝ) N]) hErr hm

theorem prime_log_error_of_smoothed_mass_from_log {N : ℕ} (hlog : 97/4≤Real.log (N:ℝ))
    {a b : ℝ}
    (hm : a*N-4096≤smoothSum N ∧ smoothSum N≤b*N+4096) :
    a-3/2-7557/10000-1/100000≤primeLogError N ∧
      primeLogError N≤b-3/2-3767681/5000000+1/100000 := by
  have hLarge := large_index_from_log hlog
  have hL := log_growth (show 0<N by omega) hlog
  have hN : (32768000000:ℝ)≤N := by exact_mod_cast hLarge
  exact prime_log_error_of_smoothed_mass_with_error (by omega)
    (by linarith only [hL,Nat.cast_nonneg (α:=ℝ) N])
    (by nlinarith only [mul_le_mul_of_nonneg_right hN (Nat.cast_nonneg (α:=ℝ) N)]) hm

theorem prime_log_error_of_smoothed_mass {N : ℕ} (hlog : 49≤Real.log (N:ℝ))
    {a b : ℝ}
    (hm : a*N-4096≤smoothSum N ∧ smoothSum N≤b*N+4096) :
    a-3/2-7557/10000-1/100000≤primeLogError N ∧
      primeLogError N≤b-3/2-3767681/5000000+1/100000 :=
  prime_log_error_of_smoothed_mass_from_log (by linarith only [hlog]) hm

/-- Averaging the factorial identity yields a prime-log enclosure of
width `0.08010` at the original high cutoff. -/
theorem prime_log_error_interval {N : ℕ} (hN : Real.exp 812≤(N:ℝ)) :
    (-137082/100000:ℝ)≤primeLogError N ∧ primeLogError N≤(-129072/100000:ℝ) := by
  have hlog := (Real.le_log_iff_exp_le ((Real.exp_pos _).trans_le hN)).mpr hN
  obtain ⟨hlo,hhi⟩ := smooth_mass_bounds hlog
  have h := prime_log_error_of_smoothed_mass (a:=88489/100000) (b:=96280/100000)
    (by linarith only [hlog]) ⟨by linarith only [hlo],by linarith only [hhi]⟩
  exact ⟨by linarith only [h.1],by linarith only [h.2]⟩

end
end TwinJacobsthal.Pass207
