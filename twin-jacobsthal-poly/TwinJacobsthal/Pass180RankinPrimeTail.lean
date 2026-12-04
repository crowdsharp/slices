import TwinJacobsthal.Pass180RankinSmooth
import TwinJacobsthal.Pass105VTail
import TwinJacobsthal.Pass178RankinLogBounds

open scoped BigOperators
namespace TwinJacobsthal.Pass180

noncomputable def eulerTaylorLowerRat (r : ℚ) : ℚ :=
  (∑ i ∈ Finset.range 11, r ^ (i + 2) / (i + 2)) - r ^ (13 : ℕ) / (1 - r)

theorem euler_taylor_lower_rat_cast (r : ℚ) :
    (eulerTaylorLowerRat r : ℝ) =
      (∑ i ∈ Finset.range 11, (r : ℝ) ^ (i+2) / (i+2)) - (r : ℝ) ^ (13 : ℕ) / (1-r) := by
  push_cast [eulerTaylorLowerRat]
  rfl

theorem euler_excess_ge_rational_taylor {r : ℚ} (h₀ : 0 ≤ (r : ℝ)) (h₁ : (r : ℝ) < 1) :
    (eulerTaylorLowerRat r : ℝ) ≤ eulerExcess (r : ℝ) := by
  have h := (abs_le.mp (Real.abs_log_sub_add_sum_range_le
    (by rwa [abs_of_nonneg h₀]) 12)).2
  rw [abs_of_nonneg h₀, Finset.sum_range_succ'] at h
  norm_num [Nat.cast_succ, add_assoc] at h
  rw [euler_taylor_lower_rat_cast, eulerExcess]
  norm_num
  linarith only [h]

noncomputable def mertensSamplePrimes : Finset ℕ := {2,3,5,7,11,13,17,19,23,29,31}

noncomputable instance mertensSamplePrimesArePrime :
    Decidable (∀ p ∈ mertensSamplePrimes, p.Prime) := inferInstance

theorem mertens_sample_primes_prime : ∀ p ∈ mertensSamplePrimes, p.Prime := by
  decide +kernel

theorem rankin_mertens_constant_upper : Pass100Replay.primeReciprocalSeriesConstant ≤ 2653/10000 := by
  have hq : (312 / 1000 : ℚ) ≤ ∑ p ∈ mertensSamplePrimes, eulerTaylorLowerRat (1 / (p : ℚ)) := by
    decide +kernel
  have hqR : (312 / 1000 : ℝ) ≤ ∑ p ∈ mertensSamplePrimes, (eulerTaylorLowerRat (1 / (p : ℚ)) : ℝ) := by
    have hh : ((312 / 1000 : ℚ) : ℝ) ≤ ((∑ p ∈ mertensSamplePrimes, eulerTaylorLowerRat (1 / (p : ℚ)) : ℚ) : ℝ) :=
      Rat.cast_le.mpr hq
    push_cast at hh
    exact hh
  have hinc : mertensSamplePrimes ⊆ Finset.range 32 := by decide +kernel
  have hc : (312 / 1000 : ℝ) ≤ mertensLogCorrectionConstant := by
    refine hqR.trans ((Finset.sum_le_sum ?_).trans
      ((Finset.sum_le_sum_of_subset_of_nonneg hinc (fun p _ _ => mertensLogCorrectionTerm_nonneg p)).trans
        (mertensLogCorrectionPartial_le_constant 32)))
    intro p hp
    have hprime := mertens_sample_primes_prime p hp
    have hpR : (1 : ℝ) < p := by exact_mod_cast hprime.one_lt
    rw [mertensLogCorrectionTerm, if_pos hprime, ← eulerExcess]
    have hpos : (0 : ℝ) < p := by linarith
    have hlow : (0 : ℝ) ≤ (↑(1 / (p : ℚ)) : ℝ) := by push_cast; positivity
    have hhigh : (↑(1 / (p : ℚ)) : ℝ) < 1 := by push_cast; exact (div_lt_one hpos).mpr hpR
    simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_natCast] using
      euler_excess_ge_rational_taylor hlow hhigh
  unfold Pass100Replay.primeReciprocalSeriesConstant
  linarith only [hc, eulerMascheroniConstant_enclosure_pass34.2]

theorem rankin_prime_tail_moments {N : ℕ} (hN : 4000000 ≤ N) :
    (∑ p ∈ (N+1).primesBelow, Real.log (p : ℝ) / (p : ℝ)) ≤ Real.log (N : ℝ) ∧
    (∑ p ∈ (N+1).primesBelow, 1 / (p : ℝ)) ≤ Real.log (Real.log (N : ℝ)) + 3192/10000 := by
  constructor
  · exact (Pass105.prime_log_mass_upper_fractional hN).trans (sub_le_self _ (by norm_num))
  · obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le (show 2 ≤ N by omega)
    have he : n + 2 = N := by omega
    have h := (Pass100Replay.primeReciprocal_centered_of_log_bounds n
        (a := -(44/25 : ℝ)) (b := -(968/1000 : ℝ)) (by
      intro k hk
      rw [he] at hk
      unfold Pass100Replay.primeLogError Pass100Replay.primeLogPartial
      constructor
      · linarith only [Pass100Replay.prime_log_div_sum_lower_tighter (by omega : 1 ≤ k)]
      · linarith only [Pass105.prime_log_mass_upper_fractional (hN.trans hk)])).2
    have he' : n+3 = N+1 := by omega
    rw [he', he] at h
    have hsum : primeReciprocalPartial (N+1) = ∑ p ∈ (N+1).primesBelow, 1 / (p : ℝ) := by
      simp [primeReciprocalPartial, primeReciprocalTerm, Nat.primesBelow, Finset.sum_filter]
    rw [hsum] at h
    have hN' : (4000000 : ℝ) ≤ N := by exact_mod_cast hN
    have hExp := (Pass178.exp_enclosure16 (r := 15) (by norm_num) (by norm_num)).2
    have hBox : Pass178.expHi16 (15 : ℚ) ≤ 4000000 := by decide +kernel
    have hLog : (15 : ℝ) ≤ Real.log (N : ℝ) := by
      apply (Real.le_log_iff_exp_le (by positivity)).mpr
      exact (by exact_mod_cast hExp : Real.exp 15 ≤ (Pass178.expHi16 15 : ℝ)).trans
        ((by exact_mod_cast hBox : (Pass178.expHi16 15 : ℝ) ≤ 4000000).trans hN')
    have hNum : (1 : ℝ)/(N : ℝ) ≤ 1/1000 :=
      one_div_le_one_div_of_le (by norm_num) (by linarith only [hN'])
    have hErr : (-(968/1000 : ℝ)-(-(44/25 : ℝ))+1/(N : ℝ))/Real.log (N : ℝ) ≤ 793/15000 := by
      have hd : 0 < Real.log (N : ℝ) := by linarith only [hLog]
      rw [div_le_iff₀ hd]
      linarith only [hNum, hLog]
    linarith only [h, hErr, rankin_mertens_constant_upper]

/-- At large smoothness cutoffs both prime moments follow from the checked
prime-log enclosure and the reciprocal Abel estimate. -/
theorem rankin_smooth_pairs_large_cutoff (U : ℕ) {N : ℕ} (hN : 4000000 ≤ N)
    {Y η : ℝ} (hY : 0 < Y) (hNY : Real.log (N : ℝ) ≤ Y) (hη : 0 ≤ η) (hσ : η/Y ≤ 1/3) :
    ((smoothTwinMembers U (N+1)).card : ℝ) ≤
      2*((U : ℝ)+2)*Y*Real.exp
        (-(η/Y)*Real.log ((U : ℝ)+2)+(Real.exp η-1+3192/10000+8653/10000)) := by
  obtain ⟨hm, hh⟩ := rankin_prime_tail_moments hN
  have hlogpos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < N by omega))
  refine rankin_smooth_pairs U (N+1) hY hη hσ ?_ (hm.trans hNY)
    (hh.trans (add_le_add_right (Real.log_le_log hlogpos hNY) _))
  intro p hp
  have hpN : p ≤ N := Nat.lt_succ_iff.mp (Nat.lt_of_mem_primesBelow hp)
  exact (Real.log_le_log (by exact_mod_cast (Nat.prime_of_mem_primesBelow hp).pos)
    (by exact_mod_cast hpN)).trans hNY

end TwinJacobsthal.Pass180
