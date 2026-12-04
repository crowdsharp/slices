import TwinJacobsthal.Pass102Moment
import TwinJacobsthal.GPrimeLogCertificate000
import TwinJacobsthal.EulerConstantPreciseNumerics
import TwinJacobsthal.Pass97Signed

open scoped BigOperators
open Goldbach Goldbach.ArithmeticSupports Goldbach.LogDP
namespace TwinJacobsthal.Pass102
noncomputable section

private theorem prime_log_denominator_correction {p : ℕ} (hp : p.Prime) :
    Real.log (p:ℝ)/((p:ℝ)-1)-Real.log (p:ℝ)/p =
      (if p=2 then Real.log 2/2 else 0)+(if p=3 then Real.log 3/6 else 0)+gPrimeLogTerm p/2 := by
  by_cases h2 : p=2
  · subst p
    norm_num [gPrimeLogTerm]
    ring
  by_cases h3 : p=3
  · subst p
    norm_num [gPrimeLogTerm]
    ring
  have h5 : 5 ≤ p := by
    have h4 : p ≠ 4 := by intro h; subst p; norm_num at hp
    have ht := hp.two_le
    omega
  have hp0 : (p:ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hpr : (1:ℝ)<p := by exact_mod_cast hp.one_lt
  have hp1 : (p:ℝ)-1 ≠ 0 := by linarith
  simp only [if_neg h2, if_neg h3, zero_add, gPrimeLogTerm, if_pos (show p.Prime ∧ 5≤p from ⟨hp,h5⟩), gPrimeLogWeight]
  field_simp [hp0, hp1]
  ring

/-- This correction is bounded for every finite prime set, independently of its cutoff. -/
private theorem prime_log_denominator_correction_sum_le_four_fifths (s : Finset ℕ)
    (hs : ∀ p ∈ s, p.Prime) :
    (∑ p ∈ s, Real.log (p:ℝ)/((p:ℝ)-1))-(∑ p ∈ s, Real.log (p:ℝ)/p) ≤ 4/5 := by
  have he : (∑ p ∈ s, Real.log (p:ℝ)/((p:ℝ)-1))-(∑ p ∈ s, Real.log (p:ℝ)/p) =
      (∑ p ∈ s, if p=2 then Real.log 2/2 else 0)+
      (∑ p ∈ s, if p=3 then Real.log 3/6 else 0)+(∑ p ∈ s,gPrimeLogTerm p)/2 := by
    rw [← Finset.sum_sub_distrib]
    calc
      _ = ∑ p ∈ s, ((if p=2 then Real.log 2/2 else 0)+
          (if p=3 then Real.log 3/6 else 0)+gPrimeLogTerm p/2) :=
        Finset.sum_congr rfl (fun p hp => prime_log_denominator_correction (hs p hp))
      _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_div]
  have h2 : (∑ p ∈ s, if p=2 then Real.log 2/2 else 0) ≤ Real.log 2/2 := by
    simp only [Finset.sum_ite_eq']
    split_ifs <;> first | exact le_rfl | positivity
  have h3 : (∑ p ∈ s, if p=3 then Real.log 3/6 else 0) ≤ Real.log 3/6 := by
    simp only [Finset.sum_ite_eq']
    split_ifs <;> first | exact le_rfl | positivity
  have hg : (∑ p ∈ s,gPrimeLogTerm p) ≤ gPrimeLogSum :=
    gPrimeLogTerm_summable.sum_le_tsum s (fun p _ => gPrimeLogTerm_nonneg p)
  rw [he]
  have hs0 := (gPrimeLogSum_partial_bounds (N:=256) (by decide)).2
  have hb := gPrimeLogBracket_256
  norm_num only [GPrimeLogBracket,Prod.snd,Prod.fst,Int.cast_ofNat] at hb
  norm_num only [gPrimeLogTail,Nat.cast_ofNat] at hs0
  rw [show (256:ℝ)=2^8 by norm_num,Real.log_pow] at hs0
  norm_num at hs0
  have hsum : gPrimeLogSum ≤ 1/2 := by linarith [hb.2,Real.log_two_lt_d9]
  linarith [hsum, Real.log_two_lt_d9, log_three_enclosure_pass34.2]

theorem prime_log_div_sum_lower {N : ℕ} (hN : 1 ≤ N) :
    Real.log N-9/5 ≤ ∑ p ∈ (N+1).primesBelow, Real.log (p:ℝ)/p := by
  have hc := prime_log_denominator_correction_sum_le_four_fifths (N+1).primesBelow
    (fun p hp => (Nat.mem_primesBelow.mp hp).2)
  linarith [prime_log_pred_sum_lower hN]


theorem mean_eq (P : Finset ℕ) : mean P = ∑ p ∈ P, 2*Real.log p/p := by
  apply Finset.sum_congr rfl
  intro _ _
  ring

theorem rough_mean_lower {q : ℕ} (hq : 5≤q) : 2*Real.log q-53/10 ≤ mean (roughPrimes q) := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show q≠0 by omega)
  have hn : 1≤n := by omega
  have hpr : (n+1).primesBelow = insert 2 (insert 3 (roughPrimes (n+1))) := by
    ext p
    simp only [Nat.mem_primesBelow,Finset.mem_insert,mem_roughPrimes]
    constructor
    · rintro ⟨h,hp⟩
      by_cases h5 : 5≤p
      · exact Or.inr (Or.inr ⟨h,h5,hp⟩)
      · have := hp.eq_two_or_odd
        have := hp.two_le
        omega
    · rintro (rfl|rfl|⟨h,_,hp⟩)
      · exact ⟨by omega,by decide⟩
      · exact ⟨by omega,by decide⟩
      · exact ⟨h,hp⟩
  have h := prime_log_div_sum_lower hn
  rw [hpr,Finset.sum_insert (by simp [mem_roughPrimes]),Finset.sum_insert (by simp [mem_roughPrimes])] at h
  norm_num only [Nat.cast_ofNat] at h
  have hn0 : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  have hl : Real.log ((n+1:ℕ):ℝ) ≤ Real.log n+1/8 ∨ n<8 := by
    by_cases h8 : 8≤n
    · left
      have hnr : (8:ℝ)≤n := by exact_mod_cast h8
      have hlog := Real.log_le_sub_one_of_pos (div_pos (show (0:ℝ)<((n+1:ℕ):ℝ) by positivity) hn0)
      rw [Real.log_div (by positivity) hn0.ne'] at hlog
      have hr : ((n+1:ℕ):ℝ)/(n:ℝ) ≤ 9/8 := (div_le_iff₀ hn0).mpr (by push_cast; linarith)
      linarith
    · exact Or.inr (by omega)
  rcases hl with hl | hs
  · rw [mean_eq]
    simp_rw [mul_div_assoc]
    rw [← Finset.mul_sum]
    linarith [Real.log_two_lt_d9,log_three_enclosure_pass34.2]
  have hh := Real.log_le_log (by positivity : (0:ℝ)<(n+1:ℕ)) (show ((n+1:ℕ):ℝ)≤2^3 by exact_mod_cast (show n+1≤2^3 by omega))
  rw [Real.log_pow] at hh
  norm_num only [Nat.cast_ofNat] at hh
  have hm : 0≤mean (roughPrimes (n+1)) := Finset.sum_nonneg (fun p hp => mul_nonneg
    (by positivity) (Real.log_nonneg (by exact_mod_cast (show 1≤p by have := (mem_roughPrimes.mp hp).2.1; omega))))
  linarith [Real.log_two_lt_d9]

/-- Discrete integration of the prefix mean bounds the sum of squared logarithms. -/
theorem variance_le_mean (q : ℕ) :
    variance (roughPrimes q) ≤ (mean (roughPrimes q))^2/4 + (53/20)*mean (roughPrimes q) := by
  induction q with
  | zero => simp [variance,mean,roughPrimes]
  | succ n ih =>
    by_cases hp : 5≤n ∧ n.Prime
    · have hset : roughPrimes (n+1) = insert n (roughPrimes n) := by
        simp [roughPrimes,Finset.range_succ,Finset.filter_insert,hp]
      have hn : n ∉ roughPrimes n := by simp [mem_roughPrimes]
      let a := 2/(n:ℝ)
      let l := Real.log (n:ℝ)
      let m := mean (roughPrimes n)
      have ha : 0≤a := by dsimp [a]; positivity
      have hl : 0≤l := Real.log_nonneg (by exact_mod_cast (show 1≤n by omega))
      have hm : 2*l-53/10≤m := rough_mean_lower hp.1
      have hv : variance (roughPrimes (n+1))=a*(1-a)*l^2+variance (roughPrimes n) := by
        rw [hset,variance,Finset.sum_insert hn]; rfl
      have he : mean (roughPrimes (n+1))=a*l+m := by rw [hset,mean,Finset.sum_insert hn]; rfl
      rw [hv,he]
      change variance (roughPrimes n) ≤ m^2/4+(53/20)*m at ih
      nlinarith only [ih,mul_le_mul_of_nonneg_right hm (mul_nonneg ha hl),sq_nonneg (a*l)]
    · have hset : roughPrimes (n+1)=roughPrimes n := by
        simp [roughPrimes,Finset.range_succ,Finset.filter_insert,hp]
      rwa [hset]

theorem rough_variance {q : ℕ} (hq : 1024≤q) :
    variance (roughPrimes q) ≤ (Real.log q)^2+(53/10)*Real.log q := by
  have hm : mean (roughPrimes q) ≤ 2*Real.log q := by
    rw [mean_eq]; linarith only [Pass97.rough_log_mass hq]
  have hn : 0≤mean (roughPrimes q) := Finset.sum_nonneg (fun p hp => mul_nonneg
    (by positivity) (Real.log_nonneg (by exact_mod_cast (show 1≤p by have := (mem_roughPrimes.mp hp).2.1; omega))))
  nlinarith only [variance_le_mean q,pow_le_pow_left₀ hn hm 2,hm]

end
end TwinJacobsthal.Pass102
