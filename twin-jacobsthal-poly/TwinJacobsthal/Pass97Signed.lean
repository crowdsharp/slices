import TwinJacobsthal.Pass96SignedLower

open scoped BigOperators
open Goldbach Goldbach.ArithmeticSupports Goldbach.LogDP
namespace TwinJacobsthal.Pass97
noncomputable section

-- The next three elementary lemmas replay PrimeLogTighterBounds without
-- importing its unrelated global asymptotic estimates.
/-- An elementary upper factorial estimate retaining its negative linear term. -/
private theorem log_factorial_upper_linear {N : ℕ} (hN : 1≤N) :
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

private theorem log_add_one_le_one_percent {x : ℝ} (hx : 1024≤x) :
    Real.log x+1≤x/100 := by
  have hx0 : 0<x := by linarith
  have h := Real.log_le_sub_one_of_pos (div_pos hx0 (by norm_num : (0:ℝ)<1024))
  rw [Real.log_div hx0.ne' (by norm_num : (1024:ℝ)≠0)] at h
  have hl : Real.log (1024:ℝ)≤9 := by
    rw [show (1024:ℝ)=2^10 by norm_num, Real.log_pow]
    norm_num
    linarith [Real.log_two_lt_d9]
  linarith

/-- Keeping the factorial's linear term reduces the upper first-Mertens error. -/
private theorem prime_log_div_sum_upper_tighter {N : ℕ} (hN : 1024≤N) :
    (∑ p ∈ (N+1).primesBelow, Real.log (p:ℝ)/p)≤Real.log N+2/5 := by
  have h : (N:ℝ)*(∑ p ∈ (N+1).primesBelow, Real.log (p:ℝ)/p)≤
      Real.log (N.factorial:ℝ)+(∑ p ∈ (N+1).primesBelow, Real.log (p:ℝ)) := by
    rw [log_factorial_eq_prime_factorization, ← Finset.sum_add_distrib, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro p hp
    have hprime := (Nat.mem_primesBelow.mp hp).2
    have hl := Real.log_nonneg (show (1:ℝ)≤p by exact_mod_cast hprime.one_lt.le)
    convert mul_le_mul_of_nonneg_right (real_div_le_factorial_valuation_add_one N hprime) hl using 1 <;> ring
  have hn : (0:ℝ)<N := by exact_mod_cast (show 0<N by omega)
  have hf := log_factorial_upper_linear (show 1≤N by omega)
  have hl := log_add_one_le_one_percent (show (1024:ℝ)≤N by exact_mod_cast hN)
  have ht := prime_log_sum_le_log_four N
  have h4 : Real.log 4≤(139/100:ℝ) := by
    rw [show (4:ℝ)=2^2 by norm_num, Real.log_pow]
    norm_num
    linarith [Real.log_two_lt_d9]
  nlinarith [mul_le_mul_of_nonneg_left h4 hn.le]

theorem rough_overlap {q : ℕ} {W : ℝ} (hq : 8 ≤ q)
    (hW : (q:ℝ) ≤ W) (hcut : W ≤ (q:ℝ)^5) :
    let B := roughPrimes (⌊W⌋₊+1) \ roughPrimes q
    |LogDP.normalizedJ (roughPrimes q) W - LogDP.sieveDensity (roughPrimes q) *
      ∑ D ∈ B.powerset.filter (fun D => D.card < 5),
        (-1 : ℝ)^D.card * (∏ p ∈ D, LogDP.jWeight p) * J0Inclusive (W/(primeProduct D : ℝ))|
      ≤ 4/((q:ℝ)-7) := by
  let T := roughPrimes (⌊W⌋₊+1)
  have hnon : 0 ≤ W := (Nat.cast_nonneg _).trans hW
  have hsub : roughPrimes q ⊆ T := by
    intro p hp
    have hm := mem_roughPrimes.mp hp
    apply mem_roughPrimes.mpr
    have hf : q ≤ ⌊W⌋₊ := (Nat.le_floor_iff hnon).mpr hW
    exact ⟨by omega, hm.2⟩
  have hB : ∀ p ∈ T \ roughPrimes q, q ≤ p := by
    intro p hp
    obtain ⟨ht,hn⟩ := Finset.mem_sdiff.mp hp
    have hv := (mem_roughPrimes.mp ht).2
    by_contra! h
    exact hn (mem_roughPrimes.mpr ⟨h,hv⟩)
  have he := Pass95.normalizedJ_four_layer_error (T:=T) (B:=T \ roughPrimes q)
    (fun p hp => ⟨(mem_roughPrimes.mp hp).2.2,(mem_roughPrimes.mp hp).2.1⟩)
    Finset.sdiff_subset (by omega : 8 ≤ q) hB hnon hcut
    (fun p hp h5 hpW => mem_roughPrimes.mpr ⟨Nat.lt_succ_of_le ((Nat.le_floor_iff hnon).mpr hpW),h5,hp⟩)
  have hdiff : T \ (T \ roughPrimes q) = roughPrimes q := by
    ext p
    simp only [Finset.mem_sdiff]
    constructor
    · tauto
    · intro hp
      exact ⟨hsub hp, fun h => h.2 hp⟩
  rw [hdiff] at he
  exact he


theorem rough_log_mass {q : ℕ} (hq : 1024 ≤ q) :
    (∑ p ∈ roughPrimes q, 2*Real.log p/p) ≤ 2*Real.log q-1/3 := by
  let P := roughPrimes q
  have h2 : 2 ∉ P := by simp [P,roughPrimes]
  have h3 : 3 ∉ insert 2 P := by simp [P,roughPrimes]
  have hs : insert 3 (insert 2 P) ⊆ (q+1).primesBelow := by
    intro p hp
    rcases Finset.mem_insert.mp hp with rfl | hp
    · exact Nat.mem_primesBelow.mpr ⟨by omega,by decide⟩
    rcases Finset.mem_insert.mp hp with rfl | hp
    · exact Nat.mem_primesBelow.mpr ⟨by omega,by decide⟩
    have h := mem_roughPrimes.mp hp
    exact Nat.mem_primesBelow.mpr ⟨by omega,h.2.2⟩
  have h := (Finset.sum_le_sum_of_subset_of_nonneg (f:=fun p : ℕ => Real.log (p:ℝ)/(p:ℝ)) hs
    (fun p hp _ => div_nonneg (Real.log_nonneg (by exact_mod_cast (Nat.mem_primesBelow.mp hp).2.one_lt.le))
      (Nat.cast_nonneg _))).trans (prime_log_div_sum_upper_tighter hq)
  rw [Finset.sum_insert h3,Finset.sum_insert h2] at h
  norm_num only [Nat.cast_ofNat] at h
  change (∑ p ∈ P, 2*Real.log p/p) ≤ _
  simp_rw [mul_div_assoc]
  rw [← Finset.mul_sum]
  linarith [Real.log_two_gt_d9,Real.log_le_log (by norm_num : (0:ℝ)<2) (by norm_num : (2:ℝ)≤3)]

theorem signed_lower {q : ℕ} {X : ℝ} (hq : 1024 ≤ q)
    (hlo : 1 ≤ X) (hhi : X ≤ 5) :
    let W := (q:ℝ)^X
    let B := roughPrimes (⌊W⌋₊+1) \ roughPrimes q
    1-2/X ≤ LogDP.sieveDensity (roughPrimes q) *
      ∑ D ∈ B.powerset.filter (fun D => D.card < 5),
        (-1 : ℝ)^D.card*(∏ p ∈ D, jWeight p)*J0Inclusive (W/(primeProduct D : ℝ)) := by
  dsimp only
  have hq1 : (1:ℝ) ≤ q := by exact_mod_cast (show 1 ≤ q by omega)
  have hW : (q:ℝ) ≤ (q:ℝ)^X := by
    simpa using Real.rpow_le_rpow_of_exponent_le hq1 (by linarith : (1:ℝ) ≤ X)
  have hcut : (q:ℝ)^X ≤ (q:ℝ)^5 := by
    simpa only [← Real.rpow_natCast] using (Real.rpow_le_rpow_of_exponent_le hq1 hhi)

  have hq0 : (0:ℝ)<q := by linarith
  have hX : 0<X := by linarith
  have hlog : 0 < Real.log (q:ℝ) := Real.log_pos (by exact_mod_cast (show 1 < q by omega))
  have hprod := mul_pos hX hlog
  have hqR : (1024:ℝ) ≤ q := by exact_mod_cast hq
  have hd : 0 < (q:ℝ)-7 := by linarith
  have he := (abs_le.mp (rough_overlap (by omega : 8 ≤ q) hW hcut)).2
  have hm := (Pass96.normalizedJ_log_tail (roughPrimes q)
    (fun p hp => by have := (mem_roughPrimes.mp hp).2.1; omega)
    _ (Real.rpow_pos_of_pos hq0 X)).trans (rough_log_mass hq)
  rw [Real.log_rpow hq0] at hm
  have hloghi := log_add_one_le_one_percent hqR
  have hc : (4/((q:ℝ)-7))*(X*Real.log q) ≤ 1/3 := by
    rw [div_mul_eq_mul_div,div_le_iff₀ hd]
    nlinarith [mul_le_mul_of_nonneg_right hhi hlog.le]
  apply le_of_mul_le_mul_right _ hprod
  have hh := mul_le_mul_of_nonneg_right he hprod.le
  have hx : 2/X*(X*Real.log q) = 2*Real.log q := by field_simp <;> ring
  linarith only [hm,hh,hc,hx]

end
end TwinJacobsthal.Pass97
