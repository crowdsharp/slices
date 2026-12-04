import TwinJacobsthal.Pass212PrimeBands
import TwinJacobsthal.Pass200Chebyshev

namespace TwinJacobsthal.Pass212
open Pass168 Pass173
open scoped BigOperators
noncomputable section
set_option maxRecDepth 24000
set_option maxHeartbeats 6000000

private theorem small_step_checked :
    (List.range 154).all (fun i => decide (mobiusStep (i+1)=1))=true := by
  decide +kernel

private theorem small_step {u : ℕ} (hu : 1≤u) (hu' : u≤154) : mobiusStep u=1 := by
  have h := List.all_eq_true.mp small_step_checked (u-1) (List.mem_range.mpr (by omega))
  rw [show u-1+1=u by omega] at h
  exact of_decide_eq_true h

private theorem log_mass_below {N : ℕ} {r : ℝ} (hr : 0≤r) :
    (∑ p ∈ (N+1).primesBelow.filter (fun p : ℕ => (p:ℝ)≤r), Real.log (p:ℝ))≤(1387/1000:ℝ)*r := by
  classical
  let m := ⌊r⌋₊
  have hsub : (N+1).primesBelow.filter (fun p : ℕ => (p:ℝ)≤r) ⊆ (m+1).primesBelow := by
    intro p hp
    obtain ⟨hp₁,hp₂⟩ := Finset.mem_filter.mp hp
    exact Nat.mem_primesBelow.mpr
      ⟨Nat.lt_succ_of_le (Nat.le_floor hp₂),Nat.prime_of_mem_primesBelow hp₁⟩
  have h := Finset.sum_le_sum_of_subset_of_nonneg (f:=fun p : ℕ => Real.log (p:ℝ))
    hsub (fun p h _ => Real.log_nonneg (show (1:ℝ)≤p by exact_mod_cast (Nat.prime_of_mem_primesBelow h).one_le))
  have hlog : Real.log 4≤(1387/1000:ℝ) := by
    rw [show (4:ℝ)=2^2 by norm_num,Real.log_pow]
    linarith only [Real.log_two_lt_d9]
  exact h.trans ((prime_log_sum_le_log_four m).trans
    ((by simpa only [mul_comm] using mul_le_mul_of_nonneg_right hlog (Nat.cast_nonneg (α:=ℝ) m) : _≤_).trans
      (mul_le_mul_of_nonneg_left (Nat.floor_le hr) (by norm_num))))

private theorem square_power_error {N : ℕ} {s : ℝ} (hs : 0<s) (hsN : s^2=N) :
    |∑ p ∈ (N+1).primesBelow,(mobiusStep (N/p^2):ℝ)*Real.log p|≤(41/10)*s := by
  classical
  let P := (N+1).primesBelow
  have hPoint (p : ℕ) (hp : p∈P) : |(mobiusStep (N/p^2):ℝ)| ≤
      (if (p:ℝ)≤s then (1:ℝ) else 0)+(if (p:ℝ)≤s/12 then (23:ℝ) else 0) := by
    have hpr := Nat.prime_of_mem_primesBelow hp
    by_cases hp₁ : (p:ℝ)≤s
    · rw [if_pos hp₁]
      by_cases hp₀ : (p:ℝ)≤s/12
      · rw [if_pos hp₀,abs_le]
        obtain ⟨h₁,h₂⟩ := short_mobius_step_real_range (N/p^2)
        exact ⟨by linarith only [h₁],by linarith only [h₂]⟩
      · rw [if_neg hp₀,add_zero]
        have hLo : 1≤N/p^2 := (Nat.le_div_iff_mul_le (pow_pos hpr.pos 2)).mpr (by
          have h := pow_le_pow_left₀ (Nat.cast_nonneg (α:=ℝ) p) hp₁ 2
          rw [hsN] at h
          exact_mod_cast (show 1*p^2≤N by simpa only [one_mul] using (by exact_mod_cast h : p^2≤N)))
        have hHi : N/p^2<145 := (Nat.div_lt_iff_lt_mul (pow_pos hpr.pos 2)).mpr (by
          have h := pow_lt_pow_left₀ (show s<12*(p:ℝ) by linarith only [lt_of_not_ge hp₀]) hs.le (by decide : 2≠0)
          rw [hsN] at h
          exact_mod_cast (show (N:ℝ)<145*(p:ℝ)^2 by nlinarith only [h,sq_nonneg (p:ℝ)]))
        rw [small_step hLo (by omega),Rat.cast_one,abs_one]
    · have hsq := pow_lt_pow_left₀ (lt_of_not_ge hp₁) hs.le (by decide : 2≠0)
      rw [hsN] at hsq
      have hz : N/p^2=0 := Nat.div_eq_of_lt (by exact_mod_cast hsq)
      have hsmall : ¬(p:ℝ)≤s/12 := by linarith only [hs,lt_of_not_ge hp₁]
      simp [if_neg hp₁,if_neg hsmall,hz,mobiusStep]
  have hmass₁ := log_mass_below (N:=N) hs.le
  have hmass₂ := log_mass_below (N:=N) (show 0≤s/12 by positivity)
  calc
    _ ≤ ∑ p ∈ P, |(mobiusStep (N/p^2):ℝ)*Real.log p| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ p ∈ P, ((if (p:ℝ)≤s then (1:ℝ) else 0)+(if (p:ℝ)≤s/12 then (23:ℝ) else 0))*Real.log p :=
      Finset.sum_le_sum (fun p hp => by
        have hlog : 0≤Real.log (p:ℝ) := Real.log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primesBelow hp).one_le)
        rw [abs_mul,abs_of_nonneg hlog]
        exact mul_le_mul_of_nonneg_right (hPoint p hp) hlog)
    _ ≤ _ := by
      simp only [add_mul,Finset.sum_add_distrib,ite_mul,one_mul,zero_mul,← Finset.sum_filter,← Finset.mul_sum]
      dsimp only [P]
      linarith only [hmass₁,hmass₂,hs.le]

private theorem larger_power_error {N : ℕ} (hN : 0<N) {v : ℝ}
    (hv : 50<v) (hvN : v^3=N) (hLv : Real.log v = Real.log (N:ℝ)/3)
    (hlog₀ : 0≤Real.log (N:ℝ)) :
    |∑ p ∈ (N+1).primesBelow, ∑ e ∈ Finset.Ico 3 (N+2),
        (mobiusStep (N/p^e):ℝ)*Real.log p|≤144*v := by
  have hv₀ : 0<v := by linarith only [hv]
  let m := ⌊v⌋₊
  have hcut (p : ℕ) (h : p^3≤N) : p≤m := by
    apply Nat.le_floor
    by_contra! hh
    have hc := pow_lt_pow_left₀ hh hv₀.le (by decide : 3≠0)
    rw [hvN] at hc
    exact (not_le_of_gt hc) (by exact_mod_cast h)
  have hsub : (m+1).primesBelow ⊆ BrunTitchmarsh.primeInterval 0 v := by
    intro p hp
    obtain ⟨hpN,hPrime⟩ := Nat.mem_primesBelow.mp hp
    have hcut : (p:ℝ)≤m := by exact_mod_cast Nat.lt_succ_iff.mp hpN
    exact BrunTitchmarsh.mem_primeInterval.mpr
      ⟨hPrime,by exact_mod_cast hPrime.pos,by simpa only [zero_add] using hcut.trans (Nat.floor_le hv₀.le)⟩
  have hcard : ((m+1).primesBelow.card:ℝ)≤BrunTitchmarsh.intervalPrimeCount 0 v := by
    unfold BrunTitchmarsh.intervalPrimeCount
    exact_mod_cast (Finset.card_le_card hsub).trans_eq
      (BrunTitchmarsh.primeInterval_card_eq_primeCounting_sub (le_refl (0:ℝ)) hv₀.le)
  have hp := hcard.trans (BrunTitchmarsh.primeCounting_24225_all_lengths (le_refl (0:ℝ)) hv).le
  let t := Real.log (N:ℝ)
  rw [hLv] at hp
  have hden : 0<t/3+969/400 := by linarith only [hlog₀]
  have hpProd : ((m+1).primesBelow.card:ℝ)*t≤6*v := by
    calc
      _ ≤ (2*v/(t/3+969/400))*t := mul_le_mul_of_nonneg_right hp hlog₀
      _ = (2*v*t)/(t/3+969/400) := by ring
      _ ≤ _ := (div_le_iff₀ hden).mpr (by nlinarith only [hv₀.le])
  have hpow := Pass200.prime_power_error_count_of_cutoff_with_bound hN (by decide : 1≤3) hcut
    (show (0:ℝ)≤24 by norm_num) (fun u => by
      obtain ⟨hL,hU⟩ := short_mobius_step_real_range u
      exact abs_le.mpr ⟨by linarith only [hL],hU⟩)
  linarith only [hpow,hpProd]

/-- At this scale the squares are estimated separately from cubes and
higher powers. -/
theorem prime_power_error_low_log {N : ℕ} (hlog : 37/2≤Real.log (N:ℝ)) :
    95*(Real.log (N:ℝ)+1)+
      |∑ p ∈ (N+1).primesBelow, ∑ e ∈ Finset.Ico 2 (N+2),
        (mobiusStep (N/p^e):ℝ)*Real.log p|≤(107/100000:ℝ)*N := by
  have hN := index_at_log_floor hlog
  have hN₀ : 0<N := by omega
  have hp : (0:ℝ)<N := by exact_mod_cast hN₀
  let t := Real.log (N:ℝ)
  let s := Real.exp (t/2)
  let v := Real.exp (t/3)
  have ht : 37/2≤t := hlog
  have hs : 0<s := Real.exp_pos _
  have hv : 0<v := Real.exp_pos _
  have hsN : s^2=N := by
    unfold s
    rw [← Real.exp_nat_mul,show (2:ℕ)*(t/2)=t by push_cast; ring]
    exact Real.exp_log hp
  have hvN : v^3=N := by
    unfold v
    rw [← Real.exp_nat_mul,show (3:ℕ)*(t/3)=t by push_cast; ring]
    exact Real.exp_log hp
  have hsBase : (10390:ℝ)≤s := by
    have hE := Real.sum_le_exp_of_nonneg (x:=(37/4:ℝ)) (by norm_num) 28
    norm_num [Finset.sum_range_succ,Nat.factorial] at hE
    exact (show (10390:ℝ)≤Real.exp (37/4) by linarith only [hE]).trans
      (Real.exp_le_exp.mpr (by linarith only [ht]))
  have hvBase : (475:ℝ)≤v := by
    have hE := Real.sum_le_exp_of_nonneg (x:=(37/6:ℝ)) (by norm_num) 23
    norm_num [Finset.sum_range_succ,Nat.factorial] at hE
    exact (show (475:ℝ)≤Real.exp (37/6) by linarith only [hE]).trans
      (Real.exp_le_exp.mpr (by linarith only [ht]))
  have hsRatio : s≤(N:ℝ)/10390 := by nlinarith only [hsN,mul_le_mul_of_nonneg_right hsBase hs.le]
  have hvRatio : v≤(N:ℝ)/475^2 := by
    have h := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤475) hvBase 2
    nlinarith only [hvN,mul_le_mul_of_nonneg_right h hv.le]
  have hlin : 95*(t+1)≤(N:ℝ)/50000 := by
    have hE := mul_le_mul exp_log_floor (Real.add_one_le_exp (t-37/2))
      (by linarith only [ht]) (Real.exp_pos _).le
    rw [← Real.exp_add,show (37/2:ℝ)+(t-37/2)=t by ring,Real.exp_log hp] at hE
    linarith only [hE,ht]
  have hsq := square_power_error hs hsN
  have hc := larger_power_error hN₀ (show 50<v by linarith only [hvBase]) hvN
    (Real.log_exp _) (show 0≤t by linarith only [ht])
  have he (p : ℕ) :
      (∑ e ∈ Finset.Ico 2 (N+2), (mobiusStep (N/p^e):ℝ)*Real.log p) =
        (mobiusStep (N/p^2):ℝ)*Real.log p+
          ∑ e ∈ Finset.Ico 3 (N+2), (mobiusStep (N/p^e):ℝ)*Real.log p := by
    have hi : Finset.Ico 2 (N+2)=insert 2 (Finset.Ico 3 (N+2)) := by
      ext i
      simp only [Finset.mem_Ico,Finset.mem_insert]
      omega
    rw [hi,Finset.sum_insert (by simp : (2:ℕ)∉Finset.Ico 3 (N+2))]
  simp_rw [he]
  rw [Finset.sum_add_distrib]
  have hAbs := abs_add_le
    (∑ p ∈ (N+1).primesBelow, (mobiusStep (N/p^2):ℝ)*Real.log p)
    (∑ p ∈ (N+1).primesBelow, ∑ e ∈ Finset.Ico 3 (N+2),
      (mobiusStep (N/p^e):ℝ)*Real.log p)
  change 95*(t+1)+_≤_
  linarith only [hsq,hc,hsRatio,hvRatio,hlin,hAbs,hp.le]

end
end TwinJacobsthal.Pass212
