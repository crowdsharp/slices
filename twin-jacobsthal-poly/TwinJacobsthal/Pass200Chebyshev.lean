import TwinJacobsthal.Pass200PrimeBands
import TwinJacobsthal.Pass168PrimePowerSplit
import TwinJacobsthal.Pass168StirlingConstant

namespace TwinJacobsthal.Pass200
open scoped BigOperators
open Pass168 Pass173
noncomputable section

/-- Bound higher prime powers by counting only primes below a supplied root. -/
theorem prime_power_error_count_of_cutoff_with_bound {N k cut : ℕ} {M : ℝ} (hN : 0<N) (hk : 1≤k)
    (hCut : ∀ p : ℕ, p^k≤N → p≤cut) (hM : 0≤M)
    (hStep : ∀ u : ℕ, |(mobiusStep u:ℝ)|≤M) :
    |∑ p ∈ (N+1).primesBelow, ∑ e ∈ Finset.Ico k (N+2),
        (mobiusStep (N/p^e):ℝ)*Real.log p| ≤ M*((cut+1).primesBelow.card:ℝ)*Real.log N := by
  let E := Finset.Ico k (N+2)
  let P := (N+1).primesBelow
  let f (p e : ℕ) : ℝ := (mobiusStep (N/p^e):ℝ)*Real.log p
  have hlog : 0 ≤ Real.log (N:ℝ) :=
    Real.log_nonneg (by exact_mod_cast (show 1 ≤ N by omega))
  have hzero {p e : ℕ} (he : N < p^e) : f p e = 0 := by
    simp [f,Nat.div_eq_of_lt he,mobiusStep]
  have hterm (p : ℕ) (hp : p ∈ P) :
      |∑ e ∈ E, f p e| ≤ if p≤cut then M*Real.log N else 0 := by
    have pr := Nat.prime_of_mem_primesBelow hp
    have hpR : (0:ℝ) < p := by exact_mod_cast pr.pos
    have hplog := Real.log_nonneg (by exact_mod_cast pr.one_le : (1:ℝ) ≤ p)
    by_cases hr : p ≤ cut
    · rw [if_pos hr]
      let C := Finset.Icc 1 (Nat.log p N)
      have hsub : E.filter (fun e => p^e ≤ N) ⊆ C := by
        intro e he
        obtain ⟨hE,hpE⟩ := Finset.mem_filter.mp he
        exact Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Ico.mp hE).1; omega,
          Nat.le_log_of_pow_le pr.one_lt hpE⟩
      have hsum : (∑ e ∈ E.filter (fun e => p^e≤N), f p e) = ∑ e ∈ E, f p e :=
        Finset.sum_subset (Finset.filter_subset _ _) (fun e he hn =>
          hzero (lt_of_not_ge (fun hh => hn (Finset.mem_filter.mpr ⟨he,hh⟩))))
      rw [← hsum]
      have hbound (e : ℕ) : |f p e| ≤ M*Real.log p := by
        dsimp only [f]
        rw [abs_mul,abs_of_nonneg hplog]
        exact mul_le_mul_of_nonneg_right (hStep (N/p^e)) hplog
      have hnat : (C.card:ℝ)=(Nat.log p N:ℝ) := by simp [C]
      have hl := Real.log_le_log (pow_pos hpR (Nat.log p N))
        (show (p:ℝ)^Nat.log p N ≤ N by exact_mod_cast Nat.pow_log_le_self p hN.ne')
      rw [Real.log_pow] at hl
      calc
        _ ≤ ∑ e ∈ E.filter (fun e => p^e≤N), |f p e| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _e ∈ E.filter (fun e => p^e≤N), M*Real.log p :=
          Finset.sum_le_sum (fun e _ => hbound e)
        _ ≤ ∑ _e ∈ C, M*Real.log p :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => mul_nonneg hM hplog)
        _ = M*((Nat.log p N:ℝ)*Real.log p) := by
          rw [Finset.sum_const,nsmul_eq_mul,hnat]
          ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hl hM
    · rw [if_neg hr]
      have hE : (∑ e ∈ E, f p e) = 0 := by
        apply Finset.sum_eq_zero
        intro e he
        have h2 : k≤e := (Finset.mem_Ico.mp he).1
        have hh : N<p^k := lt_of_not_ge (fun h => hr (hCut p h))
        exact hzero (hh.trans_le (Nat.pow_le_pow_right pr.pos h2))
      simp [hE]
  calc
    _ ≤ ∑ p ∈ P, |∑ e ∈ E, f p e| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ p ∈ P, if p≤cut then M*Real.log N else 0 :=
      Finset.sum_le_sum hterm
    _ ≤ _ := by
      rw [← Finset.sum_filter]
      have hsub : P.filter (fun p => p≤cut) ⊆ (cut+1).primesBelow := by
        intro p hp
        obtain ⟨hp,hcut⟩ := Finset.mem_filter.mp hp
        exact Nat.mem_primesBelow.mpr ⟨Nat.lt_succ_of_le hcut,Nat.prime_of_mem_primesBelow hp⟩
      have h := Finset.sum_le_sum_of_subset_of_nonneg (f:=fun _ : ℕ => M*Real.log N)
        hsub (fun _ _ _ => mul_nonneg hM hlog)
      simpa only [Finset.sum_const,nsmul_eq_mul,mul_assoc,mul_left_comm] using h

/-- Bound higher prime powers by counting only primes below a supplied root. -/
theorem prime_power_error_count_of_cutoff {N k cut : ℕ} (hN : 0<N) (hk : 1≤k)
    (hCut : ∀ p : ℕ, p^k≤N → p≤cut) :
    |∑ p ∈ (N+1).primesBelow, ∑ e ∈ Finset.Ico k (N+2),
        (mobiusStep (N/p^e):ℝ)*Real.log p| ≤ 49*((cut+1).primesBelow.card:ℝ)*Real.log N := by
  apply prime_power_error_count_of_cutoff_with_bound hN hk hCut (by norm_num)
  intro u
  obtain ⟨ha,hb⟩ := real_mobius_step_range u
  exact abs_le.mpr ⟨by linarith only [ha],by linarith only [hb]⟩

theorem prime_power_error_prime_count {N : ℕ} (hN : 0<N) :
    |∑ p ∈ (N+1).primesBelow, ∑ e ∈ Finset.Ico 2 (N+2),
        (mobiusStep (N/p^e):ℝ)*Real.log p|≤49*((N.sqrt+1).primesBelow.card:ℝ)*Real.log N :=
  prime_power_error_count_of_cutoff hN (by decide) (fun _ h => Nat.le_sqrt'.mpr h)

theorem prime_power_error {N : ℕ} (hN : 0<N) :
    |∑ p ∈ (N+1).primesBelow, ∑ e ∈ Finset.Ico 2 (N+2),
        (mobiusStep (N/p^e):ℝ)*Real.log p| ≤ 49*((N.sqrt:ℝ)+1)*Real.log N := by
  have hsub : (N.sqrt+1).primesBelow ⊆ Finset.range (N.sqrt+1) :=
    fun _ hp => Finset.mem_range.mpr (Nat.mem_primesBelow.mp hp).1
  have hcard := Finset.card_le_card hsub
  simp only [Finset.card_range] at hcard
  have hc : ((N.sqrt+1).primesBelow.card:ℝ)≤(N.sqrt:ℝ)+1 := by exact_mod_cast hcard
  have hlog := Real.log_nonneg (show (1:ℝ)≤N by exact_mod_cast (show 1≤N by omega))
  exact (prime_power_error_prime_count hN).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc (by norm_num)) hlog)

theorem absorbed_error {N : ℕ} (hN : 0 < N) (hlog : 49 ≤ Real.log (N:ℝ)) :
    95*(Real.log (N:ℝ)+1)+49*((N.sqrt:ℝ)+1)*Real.log N ≤ (N:ℝ)/100000 := by
  let t := Real.log (N:ℝ)
  let u := Real.exp (t/2)
  have ht : 49 ≤ t := hlog
  have hu₁ : 1 ≤ u := Real.one_le_exp (by linarith)
  have hu₂ : u^2 = N := by
    rw [pow_two,← Real.exp_add,show t/2+t/2=t by ring]
    exact Real.exp_log (by exact_mod_cast hN : (0:ℝ)<N)
  have hbig : (10^8:ℝ)*(t+1) ≤ u := by
    have hf := Real.sum_le_exp_of_nonneg (x:=(49/2:ℝ)) (by norm_num) 25
    norm_num [Finset.sum_range_succ,Nat.factorial] at hf
    have hbase : (6000000000:ℝ)≤Real.exp (49/2) := by linarith only [hf]
    have hstep := Real.add_one_le_exp (t/2-49/2)
    have hmul := mul_le_mul hbase hstep (by linarith only [ht]) (Real.exp_pos _).le
    rw [← Real.exp_add,show (49/2:ℝ)+(t/2-49/2)=t/2 by ring] at hmul
    exact (by linarith only [ht] : (10^8:ℝ)*(t+1)≤6000000000*(t/2-49/2+1)).trans hmul
  have hs : (N.sqrt:ℝ) ≤ u := by
    have h : (N.sqrt:ℝ)^2 ≤ N := by
      exact_mod_cast (Nat.le_sqrt'.mp (le_refl N.sqrt))
    rw [← hu₂] at h
    exact (sq_le_sq₀ (Nat.cast_nonneg _) (by linarith)).mp h
  have hprod : ((N.sqrt:ℝ)+1)*t ≤ 2*(N:ℝ)/10^8 := by
    have hh : ((N.sqrt:ℝ)+1)*t ≤ (2*u)*(u/10^8) :=
      mul_le_mul (by linarith only [hs,hu₁]) (by linarith only [hbig])
        (by linarith only [ht]) (by linarith only [hu₁])
    nlinarith only [hh,hu₂]
  have hlin : t+1 ≤ (N:ℝ)/10^8 := by
    have hh := mul_le_mul_of_nonneg_right hu₁ (show 0 ≤ u by linarith only [hu₁])
    nlinarith only [hbig,hh,hu₂]
  change 95*(t+1)+49*((N.sqrt:ℝ)+1)*t ≤ _
  linarith only [hprod,hlin,Nat.cast_nonneg (α:=ℝ) N]

/-- The two quotient bands give a Chebyshev enclosure from log N = 60. -/
theorem mid_chebyshev_enclosure {N : ℕ} (hlog : 60 ≤ Real.log (N:ℝ)) :
    (983164/1000000:ℝ)*N ≤ Pass100.primeLogBefore (N+1) ∧
      Pass100.primeLogBefore (N+1) ≤ (1016815/1000000:ℝ)*N := by
  have hN := mid_large_N hlog
  have hsplit := weighted_log_factorial_split N
  have hD := signed_mid_discrepancy hlog
  dsimp only at hD
  unfold midDiscrepancyLo midDiscrepancyHi at hD
  have hP := abs_le.mp (prime_power_error (N:=N) (by omega))
  have hS := abs_le.mp (weighted_factorial_stirling_error (N:=N) (by omega))
  have hsc := stirling_constant_enclosure
  have hn := Nat.cast_nonneg (α:=ℝ) N
  have hsl := mul_le_mul_of_nonneg_left hsc.1 hn
  have hsu := mul_le_mul_of_nonneg_left hsc.2 hn
  have ha := absorbed_error (N:=N) (by omega) (by linarith only [hlog])
  exact ⟨by linarith only [hsplit,hD.2,hP.2,hS.1,hsl,ha,hn],
    by linarith only [hsplit,hD.1,hP.1,hS.2,hsu,ha,hn]⟩

end
end TwinJacobsthal.Pass200
