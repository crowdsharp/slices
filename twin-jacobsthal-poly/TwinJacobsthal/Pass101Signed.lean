import TwinJacobsthal.Pass101Wheel
import TwinJacobsthal.Pass99Signed
import Goldbach.J0EndpointTransfer

open scoped BigOperators
open Goldbach Goldbach.ArithmeticSupports Goldbach.LogDP
namespace TwinJacobsthal.Pass101
noncomputable section

def signedFour (q : ℕ) (W : ℝ) : ℝ :=
  let B := roughPrimes (⌊W⌋₊+1) \ roughPrimes q
  LogDP.sieveDensity (roughPrimes q) * ∑ D ∈ B.powerset.filter (fun D => D.card < 5),
    (-1:ℝ)^D.card*(∏ p ∈ D, jWeight p)*J0Inclusive (W/(primeProduct D : ℝ))

theorem density_eq_V (q : ℕ) : LogDP.sieveDensity (roughPrimes q)=sieveV q := by
  rw [sieveV_eq_prime_product]
  simp only [LogDP.sieveDensity,roughPrimes,strictSievePrimes,Nat.ceil_natCast,and_comm]

private theorem valid (q : ℕ) {p : ℕ} (hp : p ∈ roughPrimes q) : p.Prime ∧ 5≤p :=
  ⟨(mem_roughPrimes.mp hp).2.2,(mem_roughPrimes.mp hp).2.1⟩

theorem support_below {q : ℕ} {W : ℝ} (hW : 0≤W) (hu : W<(q:ℝ)) :
    supportSum (roughPrimes q) jWeight W = J0Inclusive W := by
  rw [supportSum_eq_divisorSum (fun p hp => (valid q hp).1)]
  change J _ W = _
  exact J_eq_J0Inclusive_of_cover (fun p hp => valid q hp) hW
    (fun p hp h5 hpW => mem_roughPrimes.mpr ⟨by exact_mod_cast hpW.trans_lt hu,h5,hp⟩)

theorem J0_lower {W : ℝ} (hW : 1≤W) : (Real.log W)^2/18 ≤ J0Inclusive W := by
  have hf := Nat.lt_floor_add_one W
  have hl := Real.log_le_log (by linarith : 0<W) hf.le
  have h := G2_half_square (hW.trans hf.le)
  rw [J0Inclusive_eq_G2_floor_succ (by linarith)]
  nlinarith only [h,pow_le_pow_left₀ (Real.log_nonneg hW) hl 2]

theorem support_lower {q : ℕ} {W : ℝ} (hq : 19≤q) (hW : (q:ℝ)≤W) :
    (Real.log q)^2/18 ≤ supportSum (roughPrimes q) jWeight W := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show q≠0 by omega)
  have hs := support_below (q:=n+1) (W:=(n:ℝ)) (Nat.cast_nonneg n) (by push_cast; linarith)
  have hg := G2_half_square (x:=((n+1:ℕ):ℝ)) (by exact_mod_cast (show 1≤n+1 by omega))
  have he := J0Inclusive_eq_G2_floor_succ (Nat.cast_nonneg n)
  simp only [Nat.floor_natCast,← Nat.cast_succ] at he
  rw [← he,← hs] at hg
  exact hg.trans (supportSum_mono_cutoff (fun p hp => jWeight_nonneg (by have := (valid _ hp).2; omega))
    ((by exact_mod_cast Nat.le_succ n : (n:ℝ)≤(n+1:ℕ)).trans hW))

theorem normalized_lower {q : ℕ} {W : ℝ} (hq : 19≤q) (hW : (q:ℝ)≤W) :
    2030790/18000000 ≤ normalizedJ (roughPrimes q) W := by
  have hV := (Pass100.lower_both_global (show (19:ℝ)≤q by exact_mod_cast hq)).1
  have h := mul_le_mul_of_nonneg_left (support_lower hq hW) (sieveV_pos q).le
  rw [normalizedJ,density_eq_V]
  linarith only [hV,h]

theorem signed_uniform {q : ℕ} {W : ℝ} (hq : 19≤q) (hW : (q:ℝ)≤W) (hu : W≤(q:ℝ)^5) :
    112/1000 ≤ signedFour q W := by
  have hg : normalizedJ (roughPrimes q) W - signedFour q W ≤
      (2/((q:ℝ)-4))*normalizedJ (roughPrimes q) W := (Pass99.signed_four_gap hq hW hu).2
  have hqR : (19:ℝ)≤q := by exact_mod_cast hq
  have hJ := (normalizedJ_bounds (P:=roughPrimes q)
    (fun p hp => by have := (valid _ hp).2; omega) W).1
  by_cases h : 300≤q
  · have hc : (300:ℝ)≤q := by exact_mod_cast h
    have he : 2/((q:ℝ)-4)≤1/148 := (div_le_iff₀ (by linarith)).mpr (by linarith)
    linarith only [hg,mul_le_mul_of_nonneg_right he hJ,normalized_lower hq hW]
  · have hq' : (q:ℝ)≤300 := by exact_mod_cast (show q≤300 by omega)
    have he := Real.sum_le_exp_of_nonneg (x:=(6:ℝ)) (by norm_num) 8
    norm_num [Finset.sum_range_succ,Nat.factorial] at he
    have hl : Real.log (q:ℝ)≤6 := (Real.log_le_iff_le_exp (by linarith)).mpr (by linarith)
    have hV := (Pass100.lower_both_global hqR).1
    have hV' : 2030790/36000000 ≤ sieveV q := by
      nlinarith only [hV,mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.log_nonneg (by linarith)) hl 2) (sieveV_pos q).le]
    have h13 : (12/5:ℝ) ≤ J0Inclusive 13 := by
      have hp (p : ℕ) (hp : p.Prime) (h5 : 5≤p) : gContourArithmetic p=2/((p:ℝ)-2) := by
        have hc : p.Coprime 6 := (coprime_six_iff_not_dvd p).mpr ⟨by
          intro hd
          rcases (Nat.dvd_prime hp).mp hd with h|h <;> omega,by
          intro hd
          rcases (Nat.dvd_prime hp).mp hd with h|h <;> omega⟩
        simp [gContourArithmetic_apply,hc,hp.squarefree,hp.primeFactors]
      have hs : ({1,5,7,11,13}:Finset ℕ) ⊆ Finset.Icc 1 13 := by decide
      have hh := Finset.sum_le_sum_of_subset_of_nonneg (f:=fun n => gContourArithmetic n) hs
        (fun n _ _ => gArithmetic_nonneg n)
      norm_num [hp 5 (by decide) (by decide),hp 7 (by decide) (by decide),
        hp 11 (by decide) (by decide),hp 13 (by decide) (by decide),
        show gContourArithmetic 1=1 by simp [gContourArithmetic_apply]] at hh
      unfold J0Inclusive
      norm_num only [Nat.floor_ofNat]
      linarith only [hh]
    rw [← support_below (q:=q) (by norm_num : (0:ℝ)≤13) (by linarith)] at h13
    have hs := h13.trans (supportSum_mono_cutoff (fun p hp => jWeight_nonneg (by have := (valid _ hp).2; omega)) (by linarith : (13:ℝ)≤W))
    have hn := mul_le_mul hV' hs (by norm_num) (sieveV_pos _).le
    rw [← density_eq_V] at hn
    change _ ≤ normalizedJ (roughPrimes q) W at hn
    have he : 2/((q:ℝ)-4)≤2/15 := (div_le_iff₀ (by linarith)).mpr (by linarith)
    linarith only [hg,hn,mul_le_mul_of_nonneg_right he hJ]

theorem signed_below {q : ℕ} {W : ℝ} (hW : 0≤W) (hu : W<(q:ℝ)) :
    signedFour q W = sieveV q * J0Inclusive W := by
  have hs : roughPrimes (⌊W⌋₊+1) ⊆ roughPrimes q := by
    intro p hp
    obtain ⟨hp',hv⟩ := mem_roughPrimes.mp hp
    have he := (Nat.le_floor_iff hW).mp (Nat.lt_succ_iff.mp hp')
    exact mem_roughPrimes.mpr ⟨by exact_mod_cast he.trans_lt hu,hv⟩
  have he : ({∅}:Finset (Finset ℕ)).filter (fun D => D.card<5)={∅} := by decide
  simp only [signedFour,Finset.sdiff_eq_empty_iff_subset.mpr hs, Finset.powerset_empty, he,
    Finset.sum_singleton, Finset.card_empty, pow_zero, Finset.prod_empty, one_mul, primeProduct,
    Nat.cast_one, div_one,density_eq_V]

theorem signed_low_exponent {q : ℕ} (hq : 19≤q) {X : ℝ} (hX : 0≤X) (hu : X<1) :
    (2030790/18000000)*X^2 ≤ signedFour q ((q:ℝ)^X) := by
  have hqR : (19:ℝ)≤q := by exact_mod_cast hq
  have hp : (0:ℝ)<q := by linarith
  have h1 : (1:ℝ)<q := by linarith
  have hW := Real.one_le_rpow h1.le hX
  have hcut : (q:ℝ)^X < q := by simpa using (Real.rpow_lt_rpow_of_exponent_lt h1 hu)
  rw [signed_below (by linarith) hcut]
  have h := mul_le_mul_of_nonneg_left (J0_lower hW) (sieveV_pos q).le
  rw [Real.log_rpow hp] at h
  have hv := mul_le_mul_of_nonneg_right (Pass100.lower_both_global hqR).1 (sq_nonneg X)
  linarith only [h,hv]

end
end TwinJacobsthal.Pass101
