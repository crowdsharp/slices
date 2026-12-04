import TwinJacobsthal.Pass200Chebyshev
import TwinJacobsthal.Pass207PrimeLog

namespace TwinJacobsthal.Pass209
open Pass168 Pass173 Pass205
open scoped BigOperators
noncomputable section

private theorem exp117_div_five_lower : (3000000000:ℝ)≤Real.exp (117/5) := by
  have h := Real.sum_le_exp_of_nonneg (x:=(117/5:ℝ)) (by norm_num) 24
  norm_num [Finset.sum_range_succ,Nat.factorial] at h
  linarith only [h]

private theorem small_index {N : ℕ} (hlog : 117/5≤Real.log (N:ℝ)) : 3000000000≤N := by
  have hpos : (0:ℝ)<N := by
    by_contra! h
    have hz : (N:ℝ)=0 := le_antisymm h (Nat.cast_nonneg _)
    rw [hz,Real.log_zero] at hlog
    norm_num at hlog
  exact_mod_cast exp117_div_five_lower.trans ((Real.le_log_iff_exp_le hpos).mp hlog)

private theorem prime_power_error_small_cutoff {N : ℕ} (hN : 0<N)
    (hlog : 117/5≤Real.log (N:ℝ)) :
    95*(Real.log (N:ℝ)+1)+
      |∑ p ∈ (N+1).primesBelow, ∑ e ∈ Finset.Ico 2 (N+2),
        (mobiusStep (N/p^e):ℝ)*Real.log p|≤(165/100000:ℝ)*N := by
  let t := Real.log (N:ℝ)
  let u := Real.exp (t/2)
  have ht : 117/5≤t := hlog
  have hu₀ : 0<u := Real.exp_pos _
  have hu₂ : u^2=N := by
    rw [pow_two,← Real.exp_add,show t/2+t/2=t by ring]
    exact Real.exp_log (by exact_mod_cast hN : (0:ℝ)<N)
  have huBase : (120000:ℝ)≤Real.exp (117/10) := by
    have hf := Real.sum_le_exp_of_nonneg (x:=(117/10:ℝ)) (by norm_num) 24
    norm_num [Finset.sum_range_succ,Nat.factorial] at hf
    linarith only [hf]
  have huL : (120000:ℝ)≤u := huBase.trans (Real.exp_le_exp.mpr (by linarith only [ht]))
  have huRatio : u≤(N:ℝ)/120000 := by
    nlinarith only [hu₂,mul_le_mul_of_nonneg_right huL hu₀.le]
  have hlin : 95*(t+1)≤u := by
    have hstep := Real.add_one_le_exp (t/2-117/10)
    have hmul := mul_le_mul huBase hstep (by linarith only [ht]) (Real.exp_pos _).le
    rw [← Real.exp_add,show (117/10:ℝ)+(t/2-117/10)=t/2 by ring] at hmul
    exact (by linarith only [ht] : (95:ℝ)*(t+1)≤120000*(t/2-117/10+1)).trans hmul
  have hs : (N.sqrt:ℝ)≤u := by
    have h : (N.sqrt:ℝ)^2≤N := by exact_mod_cast (Nat.le_sqrt'.mp (le_refl N.sqrt))
    rw [← hu₂] at h
    exact (sq_le_sq₀ (Nat.cast_nonneg _) hu₀.le).mp h
  have hsub : (N.sqrt+1).primesBelow ⊆ BrunTitchmarsh.primeInterval 0 u := by
    intro p hp
    obtain ⟨hpN,hPrime⟩ := Nat.mem_primesBelow.mp hp
    have hcut : (p:ℝ)≤N.sqrt := by exact_mod_cast Nat.lt_succ_iff.mp hpN
    exact BrunTitchmarsh.mem_primeInterval.mpr
      ⟨hPrime,by exact_mod_cast hPrime.pos,by simpa only [zero_add] using hcut.trans hs⟩
  have hcard : ((N.sqrt+1).primesBelow.card:ℝ)≤BrunTitchmarsh.intervalPrimeCount 0 u := by
    unfold BrunTitchmarsh.intervalPrimeCount
    exact_mod_cast (Finset.card_le_card hsub).trans_eq
      (BrunTitchmarsh.primeInterval_card_eq_primeCounting_sub (le_refl (0:ℝ)) hu₀.le)
  have hp := hcard.trans
    (BrunTitchmarsh.primeCounting_24225_all_lengths (le_refl (0:ℝ)) (by linarith only [huL])).le
  have hlogU : Real.log u=t/2 := by unfold u; rw [Real.log_exp]
  rw [hlogU] at hp
  have hden : 0<t/2+969/400 := by linarith only [ht]
  have hpProd : ((N.sqrt+1).primesBelow.card:ℝ)*t≤4*u := by
    calc
      _ ≤ (2*u/(t/2+969/400))*t := mul_le_mul_of_nonneg_right hp (by linarith only [ht])
      _ = (2*u*t)/(t/2+969/400) := by ring
      _ ≤ _ := (div_le_iff₀ hden).mpr (by nlinarith only [hu₀.le])
  have hpow := Pass200.prime_power_error_prime_count hN
  change 95*(t+1)+_≤_
  nlinarith only [hlin,hpow,hpProd,huRatio]

/-- The signed quotient bands and a prime-count bound reduce the discrepancy
at logarithmic index 23.4. -/
theorem chebyshev_small_cutoff {N : ℕ} (hlog : 117/5≤Real.log (N:ℝ)) :
    (9767/10000:ℝ)*N≤Pass100.primeLogBefore (N+1) ∧
      Pass100.primeLogBefore (N+1)≤(102318/100000:ℝ)*N := by
  have hN := small_index hlog
  have hN₀ : 0<N := by omega
  have hD := Pass200.signed_two_band_discrepancy (C₁:=278/100) (C₂:=428/100) (T:=112/100)
    (by norm_num) (by norm_num) (by norm_num)
    (fun _ hu huv => Pass200.band_mass_after_log117_div_five hlog hN₀ hu huv)
    (Pass100.theta_upper (by omega : 180000≤N/16384))
  dsimp only at hD
  have hsplit := weighted_log_factorial_split N
  have hS := abs_le.mp (weighted_factorial_stirling_error (N:=N) (by omega))
  have hsc := stirling_constant_enclosure
  have hn := Nat.cast_nonneg (α:=ℝ) N
  have hsl := mul_le_mul_of_nonneg_right hsc.1 hn
  have hsu := mul_le_mul_of_nonneg_right hsc.2 hn
  have ha := prime_power_error_small_cutoff hN₀ hlog
  have hb := le_abs_self (∑ p ∈ (N+1).primesBelow, ∑ e ∈ Finset.Ico 2 (N+2),
    (mobiusStep (N/p^e):ℝ)*Real.log p)
  have hc := neg_le_abs (∑ p ∈ (N+1).primesBelow, ∑ e ∈ Finset.Ico 2 (N+2),
    (mobiusStep (N/p^e):ℝ)*Real.log p)
  exact ⟨by linarith only [hsplit,hD.2,hb,hS.1,hsl,ha,hn],
    by linarith only [hsplit,hD.1,hc,hS.2,hsu,ha,hn]⟩

private theorem small_grid_has_large_floor {N d : ℕ} (hlog : 49/2≤Real.log (N:ℝ))
    (hd : 0<d) (hd' : d≤384) : 117/5≤Real.log (⌊gridCut N 128 d⌋₊:ℝ) := by
  have hN := small_index (N:=N) (by linarith only [hlog])
  have hpos : (0:ℝ)<N := by exact_mod_cast (show 0<N by omega)
  have hNt := (Real.le_log_iff_exp_le hpos).mp hlog
  have h11 := Real.sum_le_exp_of_nonneg (x:=(11/10:ℝ)) (by norm_num) 8
  norm_num [Finset.sum_range_succ,Nat.factorial] at h11
  have hExp : (3001/1000:ℝ)*Real.exp (117/5)≤Real.exp (49/2) := by
    have hh := mul_le_mul_of_nonneg_right
      (show (3001/1000:ℝ)≤Real.exp (11/10) by linarith only [h11]) (Real.exp_pos (117/5)).le
    rwa [← Real.exp_add,show (11/10:ℝ)+117/5=49/2 by norm_num] at hh
  have hCut : (N:ℝ)/3≤gridCut N 128 d := by
    apply (le_div_iff₀ (by exact_mod_cast hd : (0:ℝ)<d)).mpr
    have hdR : (d:ℝ)≤384 := by exact_mod_cast hd'
    nlinarith only [mul_le_mul_of_nonneg_left hdR (show (0:ℝ)≤N/3 by positivity)]
  have hm : Real.exp (117/5)≤(⌊gridCut N 128 d⌋₊:ℝ) := by
    linarith only [hExp,hNt,hCut,Nat.lt_floor_add_one (gridCut N 128 d),exp117_div_five_lower]
  exact (Real.le_log_iff_exp_le ((Real.exp_pos _).trans_le hm)).mpr hm

theorem small_grid_mass {N d : ℕ} (hlog : 49/2≤Real.log (N:ℝ)) (hd : 0<d) (hd' : d≤384) :
    (9767/10000:ℝ)*gridCut N 128 d-1≤gridTheta N 128 d ∧
      gridTheta N 128 d≤(102318/100000:ℝ)*gridCut N 128 d := by
  have h := chebyshev_small_cutoff (small_grid_has_large_floor hlog hd hd')
  have h₁ := Nat.lt_floor_add_one (gridCut N 128 d)
  have h₂ := Nat.floor_le (show 0≤gridCut N 128 d by unfold gridCut; positivity)
  exact ⟨by unfold gridTheta; linarith only [h.1,h₁],
    h.2.trans (mul_le_mul_of_nonneg_left h₂ (by norm_num))⟩

end
end TwinJacobsthal.Pass209
