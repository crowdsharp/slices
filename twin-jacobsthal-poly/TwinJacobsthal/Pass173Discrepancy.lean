import TwinJacobsthal.Pass168BandBudget
import TwinJacobsthal.Pass173BrunBands
import TwinJacobsthal.Pass173MobiusRange

namespace TwinJacobsthal.Pass173
open scoped BigOperators
open Pass168
noncomputable section

theorem large_N {N : ℕ} (hlog : 800 ≤ Real.log (N:ℝ)) :
    32768000000 ≤ N := by
  have hn : (0:ℝ) < N := by
    by_contra! h
    have hz : (N:ℝ)=0 := le_antisymm h (Nat.cast_nonneg _)
    rw [hz,Real.log_zero] at hlog
    norm_num at hlog
  have he := (Real.le_log_iff_exp_le hn).mp hlog
  have h := Real.sum_le_exp_of_nonneg (x:=(800:ℝ)) (by norm_num) 6
  norm_num [Finset.sum_range_succ,Nat.factorial] at h
  exact_mod_cast (show (32768000000:ℝ) ≤ N by linarith only [h,he])

theorem real_mobius_step_range (u : ℕ) :
    (-46:ℝ) ≤ (mobiusStep u:ℝ) ∧ (mobiusStep u:ℝ) ≤ (48023/1000:ℝ) := by
  have hlo : (-46:ℚ) ≤ mobiusStep u := (mobius_step_range u).1
  have hhi : mobiusStep u ≤ (48023/1000:ℚ) := (mobius_step_range u).2
  refine ⟨by exact_mod_cast hlo,?_⟩
  simpa only [Rat.cast_div,Rat.cast_ofNat] using (Rat.cast_le (K:=ℝ)).mpr hhi

/-- The exact band certificate and the uniform step bound control the
entire prime discrepancy in the factorial decomposition. -/
theorem signed_prime_discrepancy_bounds {N : ℕ} (hlog : 800 ≤ Real.log (N:ℝ)) :
    let discrepancy := ∑ p ∈ (N+1).primesBelow, ((mobiusStep (N/p):ℝ)-1)*Real.log p;
    -(6246712143037/400000000000000:ℝ)*N ≤ discrepancy ∧
      discrepancy ≤ (50542991421157/3200000000000000:ℝ)*N := by
  have hN := large_N hlog
  let err (u : ℕ) : ℝ := (mobiusStep u:ℝ)-1
  let P := (N+1).primesBelow
  let z (p : ℕ) : ℝ := err (N/p)*Real.log p
  let T := P.filter (fun p => 16384 ≤ N/p)
  let M : ℝ := (203/100:ℝ)*N
  have hc := signed_band_discrepancy_bounds (M:=M) (by dsimp [M]; positivity)
    (bandMass N) (bandMass_nonneg N) (fun _ hu hv => bandMass_le hlog (by omega) hu hv)
  dsimp only at hc
  change -(6124421801:ℝ)*M/10^12 ≤ _ ∧ _ ≤ 6211291867*M/10^12 at hc
  have hshort := exact_band_sum N err
  have hshort' : -(6124421801:ℝ)*M/10^12 ≤ (∑ p ∈ P.filter (fun p => N/p<16384),z p) ∧
      (∑ p ∈ P.filter (fun p => N/p<16384),z p) ≤ 6211291867*M/10^12 := by
    rw [← hshort]
    exact hc
  have hsplit : (∑ p ∈ P.filter (fun p => N/p<16384),z p) + (∑ p ∈ T,z p) = ∑ p ∈ P,z p := by
    have h := Finset.sum_filter_add_sum_filter_not P (fun p => N/p<16384) z
    simpa only [not_lt] using h
  have htheta : (∑ p ∈ T, Real.log (p:ℝ)) ≤ (111/100:ℝ)*((N:ℝ)/16384) := by
    change (∑ p ∈ (N+1).primesBelow.filter (fun p => 16384 ≤ N/p), Real.log (p:ℝ)) ≤ _
    rw [quotient_tail_finset]
    have hcut : 2000000 ≤ N/16384 := by omega
    have h := Pass105.theta_upper hcut
    exact h.trans (mul_le_mul_of_nonneg_left
      ((le_div_iff₀ (by norm_num : (0:ℝ)<16384)).mpr (by
        exact_mod_cast Nat.div_mul_le_self N 16384)) (by norm_num))
  have hpoint (p : ℕ) (hp : p ∈ T) :
      (-47:ℝ)*Real.log p ≤ z p ∧ z p ≤ (47023/1000:ℝ)*Real.log p := by
    have hprime := Nat.prime_of_mem_primesBelow (Finset.mem_filter.mp hp).1
    have hln := Real.log_nonneg (by exact_mod_cast hprime.one_le : (1:ℝ) ≤ p)
    obtain ⟨hl,hh⟩ := real_mobius_step_range (N/p)
    exact ⟨mul_le_mul_of_nonneg_right (show (-47:ℝ) ≤ err (N/p) by dsimp [err]; linarith) hln,
      mul_le_mul_of_nonneg_right (show err (N/p) ≤ (47023/1000:ℝ) by dsimp [err]; linarith) hln⟩
  have hlo := Finset.sum_le_sum (fun p hp => (hpoint p hp).1)
  have hhi := Finset.sum_le_sum (fun p hp => (hpoint p hp).2)
  rw [← Finset.mul_sum] at hlo hhi
  change -(6246712143037/400000000000000:ℝ)*N ≤ (∑ p ∈ P, z p) ∧
    (∑ p ∈ P, z p) ≤ (50542991421157/3200000000000000:ℝ)*N
  dsimp only [M] at hshort'
  exact ⟨by linarith only [hshort'.1,hlo,htheta,hsplit],
    by linarith only [hshort'.2,hhi,htheta,hsplit]⟩

end
end TwinJacobsthal.Pass173
